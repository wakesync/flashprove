#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# python3 tools/shown.py PAGE: called by check.sh. All Lean on the page's cards has to stand, as whole declarations, in the files under
# PageAxioms.lean, and its theorems in Theorems/, and be those listed there, but one. It reads no words, scripts, comments or listings of files.
import base64, gzip, html, json, re, sys
from pathlib import Path
page, out = Path(sys.argv[1]).read_text(), Path('..')
if '"built":true' not in page: sys.exit('the page was printed without a build')
markup = json.loads(re.search(r'<script type="application/json">(.*?)</script>', page, re.S)[1])['markup']
text, parts, at = re.search(r'<main>\s*<noscript>(.*?)</noscript>', page, re.S)[1].encode('utf-16-le'), [], 0
for n in map(int, gzip.decompress(base64.b64decode(markup['steps'].split(',')[1])).split(b',')):
    parts.append(b'' if n == 1 else markup['pieces'][(n - 3) // 2].encode('utf-16-le') if n % 2 else text[at:at + n])
    at += 2 if n == 1 else 0 if n % 2 else n
page = b''.join(parts).decode('utf-16-le')
def plain(code):
    code = re.sub(r'("(?:\\.|[^"\\\n])*"|\'\\?.\')|/-.*?-/|--[^\n]*', lambda m: m[1] or '', code, flags=re.S)
    return re.sub(r'\s*\n(?=\S)|\s*$', '\n', re.sub(r'[ \n]*\n +(?=\S)| +', ' ', '\n' + code))
files, todo = {}, ['PageAxioms']
while todo:
    m = todo.pop()
    for d in ['lean-spec', 'lean-spec/rust', 'lean', 'lean/Library', 'readable', 'readable/Runs', 'readable/out/written', 'proved']:
        f = out / d / (m.replace('.', '/') + '.lean')
        if m not in files and f.exists(): files[m] = f.read_text(); todo += re.findall(r'(?m)^import (\S+)', files[m])
sources = ''.join(plain(x) for m, x in files.items() if not re.match('Proofs|RustProofs|Direct|Sets|Consts|Run|Certs|FV', m))
cards = {}
for name, code in re.findall(r'<div class=code data-of=([^>]+)>(.*?)</div>', page, re.S):
    cards[name] = cards.get(name, '') + html.unescape(re.sub('<summary>(proof|docstring)</summary>|<[^>]*>', '', code))
surface = ''.join(plain(x) for m, x in files.items() if '.Surface.' in m)
bad = [n for n, code in cards.items() if any(plain(code).rstrip() + '\n' not in x for x in [sources] + ('.Surface.' in n) * [surface])]
listed, shown = set(re.findall(r'#print axioms (\S+)', files['PageAxioms'])), set(re.findall(r'"card theorem" id=([^>]+)>', page))
theorems = ''.join(plain(x) for m, x in files.items() if m.startswith('Theorems.'))
bad += [n for n in shown & set(cards) if plain(cards[n]).rstrip() not in theorems or not re.search(rf'\ntheorem {n.removeprefix("Statements.").removeprefix("Surface.")} ', plain(cards[n]))]
# No card shows an earlier definition whose name Surface/ defines again, and all that Surface/ defines outside Code/ is shown.
named = lambda text: set(re.findall(r'\n(?:[a-z@\[\]]+ )*(?:def|abbrev|structure|inductive|class|opaque) ([^\s:({\[]+)', text))
again = named(surface)
bad += [n for n, code in cards.items() if n.startswith('Statements.') and plain(code).rstrip() + '\n' not in surface and again & (named(plain(code)) | {n.removeprefix('Statements.')})]
bad += named(''.join(plain(x) for m, x in files.items() if re.match(r'\w+\.Surface\.(?!Code)', m))) - named(''.join(c for c in map(plain, cards.values()) if c.rstrip() + '\n' in surface))
# Proofs/Bridge/Stated has the text of each theorem of Surface/ and is read without the rest of Bridge/; Tied proves each from its theorem.
def stated(m):
    a, b = next((m[2][:k.start()], m[2][k.end():]) for k in re.finditer(' : ', m[2]) if sum(map(m[2][:k.start()].count, '([{⦃')) == sum(map(m[2][:k.start()].count, ')]}⦄')))
    return f'\ndef New.{m[1]} : Prop := ' + (a and f'∀{a}, ') + b
bad += [m for m, x in files.items() if m.startswith('Theorems.Surface.') and plain(files.get('Proofs.Bridge.Stated' + m[16:], '')) !=
  re.sub(r'\ntheorem (\S+)(.*) := by with_reducible_and_instances exact .*', stated, re.sub(r'\nimport Proofs\.Bridge\S*', '', plain(x)))]
bad += [m for m, x in files.items() if re.search(r'import +(Proofs\.Bridge|Theorems\.Surface)', x) and not re.match(r'Proofs\.Bridge\.(?!Stated)|Theorems\.Surface|PageAxioms', m)]
tied = plain((out / 'lean-spec/Proofs/Bridge/Tied.lean').read_text())
bad += [n for n in listed if '.Surface.' in n and '\ntheorem Tied.{0} : New.{0} := by unfold New.{0}; with_reducible_and_instances exact @{1}\n'.format(n[19:], n) not in tied]
# Six pieces have no declaration of their name.
bad += [n for n in cards if n.split('.')[-1] not in 'int instDecidableEq array_ array__ alternatives instMonadRandomizedAlgorithm'.split() and not re.search(
  rf'\n([a-z@\[\]]+ )+(\S+\.)?{re.escape(html.unescape(n).strip(chr(34)).split(".")[-1])}[\s.]', plain(cards[n]))]
print(len(cards), 'pieces,', len(shown), 'theorems')
if at != len(text) or bad or shown ^ listed != {'Statements.publishedProtocolsExpand'} or shown - set(cards): sys.exit(f'not in the sources: {bad or shown ^ listed}')
