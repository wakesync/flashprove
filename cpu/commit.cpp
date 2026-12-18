// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Commitments, stacks and openings: MACHINE.md, section 5.
#include <filesystem>
#include <set>

#include "machine.h"

using Rows = vector<vector<F>>;  // card after card

struct Tree {
  Rows code;  // in the order of a leaf
  Levels levels;
};

static void append_limbs(vector<F>& row, const uint16_t* words, i64 len, i64 quarter) {
  if (quarter && len > quarter) fail("the limbs don't fit");
  row.resize(row.size() + 3 * quarter + len);
  for (i64 j = 0; j < len; j++) row.end()[(Limb(words[j]).number - 3) * quarter + j - len] = F(Limb(words[j]).value);
}

static void append_entries(const Json& part, int card, vector<F>* rows, i64 across = 0) {
  i64 count = part.num("rows");
  if (part.find("blocks")) {
    i64 len = part.num("len"), start = rows[0].size();
    for (i64 i = 0; i < count; i++) rows[i].resize(start + len);
    for (auto& block : part["blocks"]) {
      View from = block;
      vector<i64> dims = block.nums("dims");
      i64 n = 1;
      for (i64 d : dims) n *= d;
      vector<i64> to = strided(block.num("at"), block.nums("to"), dims, 0, n);
      if (to.back() >= count * len || block.num("digit") + block.num("digits") > from.b->digits) fail("a block leaves its part or its buffer");
      for (i64 i = 0; i64 e : from.entries(card, dims, 0, n)) {
        i128 x = 0;
        for (int d = block.num("digits"); d--;) x = x * 256 + from.b->on<int8_t>(card)[(block.num("digit") + d) * from.b->n + e];
        rows[to[i] / len][start + to[i] % len] = x, i++;
      }
    }
    return;
  }
  View v = part;
  v.expect_numbers();
  for (i64 i = 0, len = part.num("len"); i < count; i++, v.o += part.num("stride", 0)) {
    i64 first = v.start(card, len);
    if (v.b->exact()) append_limbs(rows[i], v.b->on<uint16_t>(card) + first, len, across / 4);
    else for (i64 j = 0; j < len; j++) rows[i].push_back(v.b->value(card, first + j));
  }
}

static Rows whole_rows(const Json& op, i64 R) {
  Rows rows(cards * R);
  for (int card = 0; card < cards; card++) {
    for (i64 first = 0; auto& part : op["parts"]) {
      if ((first += part.num("rows")) > rows.size() || part.num("len") > op.num("across")) fail("the runs don't fit");
      append_entries(part, card, &rows[first - part.num("rows")], op.num("across"));
    }
    for (auto& row : rows) row.resize((card + 1) * op.num("across"));
  }
  return rows;
}

static void deal_numbers(const Json& op, Buffer& out, i64 run, i64 R) {
  std::ranges::fill(out.data, 0);
  for (i64 r = 0; auto& part : op["parts"])
    for (i64 row = 0; row < part.num("rows"); row++, r++)
      for (int card = 0; card < cards; card++) {
        View v = part;
        if (v.b->bf16 != out.bf16) fail("the parts have other powers");
        uint16_t *from = v.b->on<uint16_t>(card) + v.o + v.c * card + row * part.num("stride"), *to = out.on<uint16_t>(r / R) + (r % R * cards + card) * run;
        for (i64 i = part.num("len"); i--;) {
          int limb = Limb(from[i]).number;
          to[limb * run / 4 + i] = from[i] - (limb << 13);
        }
      }
}

INSTRUCTION(deal) {
  Buffer& out = buffer(op["out"]);
  i64 length = cards * op.num("across"), R = out.n / length;
  if (out.exact()) return deal_numbers(op, out, length / cards, R);
  Rows rows = whole_rows(op, R);
  for (i64 r = 0; r < cards * R; r++)
    for (i64 i = 0; i < length; i++) {
      u128 biased = (rows[r][i] + F::reduce(~u128(0) / 255 * 128)).v;
      for (int d = 0; d < out.digits; d++) out.on<char>(r / R)[d * out.n + r % R * length + i] = (biased >> 8 * d) ^ 128;
    }
}

INSTRUCTION(lay) {
  Buffer& out = buffer(op["out"]);
  const Json& part = op["parts"].items[0];
  for (int card = 0; card < cards; card++) {
    Rows rows(part.num("rows"));
    append_entries(part, card, rows.data());
    for (i64 i = 0, at = op.num("from"), len = part.num("len"); i < out.n; i++, at++)
      if (!out.set_integer(card, i, (i128)(rows.at(at / len)[at % len] + F(i128(1) << 126)).v - (i128(1) << 126))) fail(out.name + " has too few digits");
  }
}

static Rows polynomials(const Json& op) {
  Rows rows;
  i64 tails = op.num("tails", 0);
  if (op.find("across")) {
    i64 R = op.num("rows");
    rows = whole_rows(op, R);
    for (i64 r = 0; r < cards * R; r++) {
      F* tail = tails ? View(op["tail"]).field(r / R, R * tails) + r % R * tails : nullptr;
      rows[r].insert(rows[r].begin(), tail, tail + tails);
    }
    return rows;
  }
  for (int card = 0; card < cards; card++)
    for (i64 count = 0; auto& part : op["parts"]) {
      for (i64 i = 0; i < part.num("rows"); i++, count++) {
        F* tail = tails ? View(op["tail"]).field(card, (count + 1) * tails) + count * tails : nullptr;
        rows.emplace_back(tail, tail + tails);
      }
      append_entries(part, card, rows.data() + rows.size() - part.num("rows"));
    }
  return rows;
}

// The cards' rows f_c of one number become the sum of X^c f_c(X^cards).
static Rows interleave(const Rows& rows) {
  Rows out(rows.size() / cards);
  for (i64 r = 0; r < out.size(); r++)
    for (i64 i = 0; i < cards * rows[r].size(); i++) out[r].push_back(rows[i % cards * out.size() + r][i / cards]);
  return out;
}

// The rows of a commit, an open or an evaluate, in the order of a leaf.
static Rows leaf_rows(const Json& op) {
  Rows rows = polynomials(op), out;
  if (op.flag("woven")) return interleave(rows);
  for (i64 i = 0; i < rows.size(); i++) out.push_back(std::move(rows[i % cards * (rows.size() / cards) + i / cards]));
  return out;
}

// Coefficients to values, in bit-reversed order.
static void transform(vector<F>& a, const vector<F>& roots) {
  for (i64 half = a.size() / 2, step = 1; half; half /= 2, step *= 2)
    for (i64 block = 0; block < a.size(); block += 2 * half)
      for (i64 j = 0; j < half; j++) {
        F x = a[block + j], y = a[block + half + j];
        a[block + j] = x + y;
        a[block + half + j] = (x - y) * roots[j * step];
      }
}

static Rows encode(Rows rows, i64 n, i64 cosets = 1) {
  n /= cosets;
  if (n & (n - 1)) fail("n is no power of two");
  vector<F> roots = {1};
  for (F w = root_of_unity(n); roots.size() < n / 2;) roots.push_back(roots.back() * w);
  parallel(rows.size(), 8 * n, [&](i64 row) {
    if (rows[row].size() > n) fail("a row is longer than its code word");
    rows[row].resize(n);
    for (vector<F> twisted = std::move(rows[row]), values; rows[row].size() < cosets * n;) {
      transform(values = twisted, roots);
      rows[row].reserve(cosets * n);
      rows[row].insert(rows[row].end(), values.begin(), values.end());
      for (F factor = 1; F& x : twisted) x *= factor, factor *= 3;
    }
  });
  return rows;
}

Levels levels_over(vector<string> leaves) {
  Levels levels = {std::move(leaves)};
  while (levels.back().size() > 1) {
    auto& below = levels.back();
    vector<string> above((below.size() + 1) / 2);
    parallel(above.size(), 50, [&](i64 i) { above[i] = 2 * i + 1 < below.size() ? H(below[2 * i] + below[2 * i + 1]) : below[2 * i]; });
    levels.push_back(std::move(above));
  }
  return levels;
}

vector<std::pair<int, i64>> siblings(vector<i64> known, i64 width) {
  vector<std::pair<int, i64>> missing;
  for (int level = 0; width > 1; level++, width = (width + 1) / 2) {
    std::set<i64> here(known.begin(), known.end()), above;
    for (i64 i : std::exchange(known, {})) {
      if ((i ^ 1) < width && !here.count(i ^ 1)) missing.emplace_back(level, i ^ 1);
      if (above.insert(i / 2).second) known.push_back(i / 2);
    }
  }
  return missing;
}

static bool of_master(const Json& op) { return op["stack"].text.starts_with("master/"); }
static string folder_of(const string& stack) {
  const char* own = stack.ends_with("safeguard") ? "--second" : stack == "index" ? "--index" : "--keep";
  return options[options.count(own) ? own : "--keep"];
}
static string kept_path(const string& stack, const string& kind) {
  if (stack.find("..") + 1) fail("no such stack");
  return folder_of(stack) + "/" + stack + "." + kind;
}

static string salt(const Json& op, u64 i) {
  if (!op.find("salt")) return "";
  return secret_block(secret_keys.at(!op.find("stack")
                                         ? "proof"
                                         : (of_master(op) ? "master" : "weights") + string(op["stack"].text.ends_with("safeguard"), '2')),
                      op.num("salt"), 0, i)
      .substr(0, 32);
}

static string salted_leaf(const string& salt, const string& content, u64 i, int tree) { return H(content + salt + little(4, i) + little(2, tree), LEAF); }

static string column(const Rows& code, i64 i) {
  string bytes;
  for (auto& row : code) bytes += bytes_of(&row[i]);
  return bytes;
}

static Levels build_tree(const Rows& code, const Json& op) {
  int number = !op.find("stack") ? 3 : !of_master(op) && std::filesystem::exists(folder_of(op["stack"].text) + "/master") ? 2 : 1;
  vector<string> leaves(op.num("n"));
  parallel(leaves.size(), 50 + 10 * code.size(), [&](i64 i) {
    leaves[i] = op.find("salt") ? salted_leaf(salt(op, i), column(code, i), i, number + 256 * (i >> 32)) : H(column(code, i));
  });
  return levels_over(std::move(leaves));
}

static std::map<string, Rows> stacks;

// Lays a kept commitment's code in that of its stack, and returns this.
static const Rows& join_stack(const Json& op) {
  Rows &code = stacks[op["stack"].text], own = encode(leaf_rows(op), op.num("n"), op.num("cosets", 1));
  code.resize(cards * op.num("total"));
  if (cards * op.num("start") + own.size() > code.size()) fail("the stack has too few rows");
  std::ranges::move(own, code.begin() + cards * op.num("start"));
  return code;
}

static string answers(const Rows& rows, const vector<F>& z) {
  vector<F> values(z.size() * rows.size());
  parallel(values.size(), 30000, [&](i64 i) {
    auto& row = rows[i % rows.size()];
    for (i64 j = row.size(); j--;) values[i] = values[i] * z[i / rows.size()] + row[j];
  });
  return bytes_of(values.data(), values.size());
}

// Fills a buffer of answers from their bytes, for R rows from the given one on.
static void read_answers(const Json& op, const string& bytes, i64 start, i64 R) {
  const i64 m = op.num("points", 2);
  for (int sets = row_sets(op), card = 0; card < sets; card++)
    for (i64 i = 0; i < m * R; i++)
      View(op[op.find("answers") ? "answers" : "in"]).field(card, m * R)[i] =
          item<F>(bytes, i % m * (bytes.size() / 16 / m) + (start + i / m) * sets + card);
}

// The bytes of all of a stack's answers, from their buffer.
static string stack_answers(const Json& op) {
  string bytes;
  for (i64 R = op.num("total"), i = 0; i < 2 * R * cards; i++) bytes += bytes_of(View(op["in"]).field(i % cards, 2 * R) + i / cards % R * 2 + i / cards / R);
  return bytes;
}

INSTRUCTION(evaluate) {
  Rows rows = leaf_rows(op);
  F* z = View(op["z"]).shared(2);
  read_answers(op, answers(rows, {z, z + 2}), 0, rows.size() / cards);
}

INSTRUCTION(aside) {}
INSTRUCTION(join) {}

// The file STACK.head has the sizes and then the seal: salt, root, sample and answers. STACK.index has a proof's head.
constexpr int SALT_AT = 32, ROOT_AT = 64, SAMPLE_AT = 96, INDEX_AT = 66, SAMPLES = 16;

static string head_of(const string& stack) { return read_file(kept_path(stack, "head")); }
static string index_of(const string& stack) { return read_file(kept_path(stack, "index")); }
static string root_of(const string& stack) { return head_of(stack).substr(ROOT_AT, 32); }
static string sizes_of(const Json& op) { return little(8, cards) + little(8, op.num("total")) + little(8, op.num("n")) + little(8, op.num("tails")); }
static vector<F> two_points(const string& bytes) { return {F::reduce(item<u128>(bytes, 0)), F::reduce(item<u128>(bytes, 1))}; }

static string frame_of(const string& stack) {
  const Json* frame = header.find(stack == "safeguard" || stack == "index" ? stack.c_str() : "model");
  return frame ? frame->text : "";
}

static string id_of_index() { return H(frame_of("index") + H(head_of("index").substr(ROOT_AT), WHOLE_FILE), ID); }

string second_key(const string& name) {
  return options.count("--second") && options.count("--weights-key") ? options["--second"] + (name == "master" ? "/master/key" : "/key") : "";
}

// Books t more shown values in the key's file; a pad's points also count apart.
static void spend(const Json& op, i64 t, bool pad = false) {
  string stack = op["stack"].text, key = of_master(op) ? "--master-key" : "--weights-key";
  if (op.find("pad")) fail("a pad has another width");
  if (options.count("--test-keys") || !options.count(key) || stack == "index") return;
  const string other = stack.ends_with("safeguard") ? second_key(of_master(op) ? "master" : "") : "", path = other.size() ? other : options[key];
  string all = read_file(path), id = H(stack.substr(of_master(op) ? 7 : 0), NAME), root = root_of(stack);
  if (pad) spend(op, t), all = read_file(path), id = H("pad" + id, NAME);
  if (all.size() % 72 != 32 || (all.find(id) + 1 && all.find(id) % 72 != 32)) fail("a key file is in doubt", 12);
  if (all.find(id) == all.npos) all += id + root + string(8, 0);
  if (all.substr(all.find(id) + 32, 32) != root) fail("these tails already hide other weights");
  if (u64& spent = *(u64*)&all[all.find(id) + 64]; spent >> 62 || i64(spent += t) > (pad ? SAMPLES : op.num("tails") - std::max<i64>(16, op.num("tails") / 256))) fail("the tails are used up", 11);
  write_file(std::filesystem::canonical(path), all);
}

static void commit_kept(const Json& op) {
  const Rows& code = join_stack(op);
  if (code.back().empty()) return;
  const string stack = op["stack"].text, root = build_tree(code, op).back()[0];
  Transcript fresh;
  fresh.chain(stack == "index" ? "sample3" : stack == "safeguard" ? "sample2" : "sample", root + frame_of(stack));
  const string sample = H(fresh.s + little(8, 0), SAMPLE);
  View(op["z"]).put(two_points(sample));
  if (!options.count("--test-keys") && !op.num("coset", 0) && std::filesystem::exists(kept_path(stack, "head"))) fail("run the setup in an empty folder");
  write_file(kept_path(stack, "head"), sizes_of(op) + (op.find("salt") ? salt(op, op.num("n")) : string(32, 0)) + root + sample);
}

INSTRUCTION(commit) {
  if (op.find("keep")) return commit_kept(op);
  Rows rows = leaf_rows(op);
  Tree tree{encode(rows, op.num("n"))};
  tree.levels = build_tree(tree.code, op);
  transcript.proof += tree.levels.back()[0];
  transcript.root(tree.levels.back()[0]);
  transcript.work(0);
  vector<F> z = transcript.outside_points(op.num("points", 2));
  for (auto& row : rows) std::fill_n(row.begin(), op.num("skip", 0) * (op.flag("woven") ? cards : 1), F(0));
  string bytes = answers(rows, z);
  transcript.send(bytes);
  View(op["z"]).put(z);
  read_answers(op, bytes, 0, rows.size() / row_sets(op));
  buffer(op["tree"]).object = std::move(tree);
}

INSTRUCTION(save) {
  const string& stack = op["stack"].text;
  spend(op, 2, op.find("skip"));
  write_file(kept_path(stack, "head"), head_of(stack) + stack_answers(op));
  if (stack == "index") write_file(kept_path(stack, "seal"), head_of(stack).substr(ROOT_AT));
}

INSTRUCTION(once) {
  const string stack = op["stack"].text, head = head_of("master/" + stack);
  const bool link = header.flag("link");
  transcript.proof += salted_leaf(head.substr(SALT_AT, 32), head.substr(ROOT_AT), 0, 0) + H(root_of(stack), COPY);
  transcript.chain(stack == "safeguard" ? link ? "link2" : "safeguard" : link ? "link" : "weights", plan() + (header.find("index") ? statement_of("index") : "") + frame_of(stack) + transcript.proof);
  transcript.proof += string(head.size() - SAMPLE_AT, 0) + head.substr(SALT_AT);  // "tie" fills in the index
}

INSTRUCTION(tie) {
  const string stack = op["stack"].text, index = bytes_of(View(op["z"]).shared(2), 2) + stack_answers(op);
  spend(op, 2, op.find("skip"));
  transcript.send(index.substr(32));
  transcript.proof.replace(INDEX_AT, index.size(), index);
  write_file(kept_path(stack, "index"), transcript.proof.substr(0, INDEX_AT + index.size()));
  write_file(kept_path("public/" + stack, "names"), little(4, 1) + root_of(stack));
  write_file(kept_path("public/" + stack, "id"), H(frame_of(stack) + transcript.proof.substr(2, 32), ID));
}

string statement_of(const string& stack) {
  if (stack == "index") return id_of_index() + head_of(stack).substr(SAMPLE_AT, 32);
  const string index = index_of(stack);
  return H(frame_of(stack) + index.substr(2, 32), ID) + H(index, WHOLE_FILE) + H(little(4, 1) + root_of(stack), WHOLE_FILE);
}

static void fold_own_runs(const Json& op, int card, i64 run) {
  Rows rows;
  for (auto& part : op["parts"]) rows.resize(rows.size() + part.num("rows")), append_entries(part, card, &rows.end()[-part.num("rows")]);
  F *out = View(op["out"]).field(card, 2 * run), *w = View(op["w"]).field(card, 2 * rows.size());
  if (!op.flag("add")) std::fill_n(out, 2 * run, F(0));
  for (int f = 0; f < 2; f++)
    for (i64 r = 0; r < rows.size(); r++)
      for (i64 i = 0; i < rows[r].size(); i++) out[f * run + i] += w[f * rows.size() + r] * rows[r][i];
}

INSTRUCTION(foldrows) {
  if (op.flag("across")) {
    for (int card = 0; card < cards; card++) fold_own_runs(op, card, op.num("n") / cards);
    return;
  }
  Rows rows = polynomials(op);
  i64 R = rows.size() / cards, run = op.num("n") / cards;
  for (int card = 0; card < cards; card++) {
    vector<F> out(2 * run);
    if (op.flag("add")) std::copy_n(View(op["out"]).field(card, 2 * run), 2 * run, out.begin());
    for (i64 r = 0; r < rows.size(); r++) {
      F* w = View(op["w"]).field(r / R, 2 * R) + r % R;
      for (i64 i = 0; i < run && card * run + i < rows[r].size(); i++)
        for (int f = 0; f < 2; f++) out[f * run + i] += w[f * R] * rows[r][card * run + i];
    }
    View(op["out"]).put(card, out);
  }
}

INSTRUCTION(given) {
  const string stack = op["stack"].text, head = head_of(stack);
  const string index = of_master(op) || stack == "index" ? head.substr(SAMPLE_AT) : index_of(stack).substr(INDEX_AT);
  if (!head.starts_with(sizes_of(op)) || index.size() != 32 * (1 + cards * op.num("total"))) fail("the saved head has other sizes");
  View(op["z"]).put(two_points(index));
  read_answers(op, index.substr(32), op.num("start"), op.num("rows"));
}

static vector<i64> drawn(const Json& op) {
  vector<i64> pos;
  for (i64 q = 0; q < op.num("t"); q++) pos.push_back(modulo(transcript.strings(op.num("first") + q), op.num("n")));
  return pos;
}

static F coset_point(i64 position, i64 size) {
  i64 reversed = 0;
  for (int b = 0; b < log2_up(size); b++) reversed = 2 * reversed + (position >> b & 1);
  return power(F(3), position / size) * power(root_of_unity(size), reversed);
}

// Sets an open's list pos. Returns the positions without those that come again later.
static vector<i64> draw_positions(const Json& op) {
  i64 t = op.num("t");
  vector<i64> pos = drawn(op), leaves;
  for (i64 q = 0; q < t; q++) {
    if (op.find("cosets")) View(op["pos"]).shared(t)[q] = coset_point(pos[q], op.num("n") / op.num("cosets"));
    else View(op["pos"]).run<u32>("list", 0, t)[q] = pos[q];
    std::erase(leaves, pos[q]);
    leaves.push_back(pos[q]);
  }
  return leaves;
}

// Fills cols from value(position, number of the row in a leaf).
static void set_columns(const Json& op, auto value) {
  i64 t = op.num("t"), R = op.num("rows"), start = op.num("start", 0), sets = row_sets(op);
  const vector<i64> pos = drawn(op);
  for (int card = 0; card < sets; card++) {
    F* cols = View(op["cols"]).field(card, R * t);
    for (i64 i = 0; i < R * t; i++) cols[i] = value(pos[i % t], (start + i / t) * sets + card);
  }
}

INSTRUCTION(open) {
  const vector<i64> leaves = draw_positions(op);
  Tree whole, *tree = op.find("keep") ? &whole : std::any_cast<Tree>(&buffer(op["tree"]).object);
  if (!tree || (tree != &whole && tree->code.size() != row_sets(op) * op.num("rows"))) fail("no tree of this size was committed");
  const Rows& code = op.find("keep") ? join_stack(op) : tree->code;
  if (options.count("--check")) set_columns(op, [&](i64 position, i64 row) { return code[row][position]; });
  if (op.flag("more")) return;
  if (op.find("keep")) {
    if (std::ranges::any_of(code, &vector<F>::empty)) fail("a commitment of the stack isn't opened");
    whole.levels = build_tree(code, op);
    if (whole.levels.back()[0] != root_of(op["stack"].text)) fail("these are not the committed rows");
    spend(op, op.num("t"));
  }
  for (i64 i : leaves) transcript.proof += salt(op, i) + column(code, i);
  for (auto [level, i] : siblings(leaves, tree->levels[0].size())) transcript.proof += tree->levels[level][i];
  if (op.find("keep")) stacks.erase(op["stack"].text);
}
