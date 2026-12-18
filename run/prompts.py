# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Open prompts for trials: nothing was picked or tuned on them."""

import difflib
import fractions
import heapq
import inspect
import statistics
import textwrap
from pydoc_data.topics import topics

LANGUAGES = """Spanish French German Portuguese Russian Chinese Japanese Korean Arabic Hindi Turkish Vietnamese Indonesian Polish Ukrainian Greek
Hebrew Thai Bengali Tamil Swahili Tagalog Finnish Hungarian Persian Georgian Armenian Welsh Basque Icelandic Amharic Yoruba Zulu Khmer Burmese
Sinhala Mongolian Somali Hausa Lao""".split()
TOPICS = [
    "explain to a child why the moon changes its shape",
    "tell a story about a fisherman who finds a bell in his net",
    "give advice on keeping vegetables fresh without a fridge",
    "describe how a village might share the water of one well",
]
CODE = [
    heapq.merge,
    heapq.nsmallest,
    heapq._siftup,
    heapq._siftdown,
    textwrap.dedent,
    textwrap.shorten,
    textwrap.indent,
    statistics.median,
    statistics.mode,
    statistics.quantiles,
    statistics.correlation,
    statistics.harmonic_mean,
    difflib.get_close_matches,
    fractions.Fraction.limit_denominator,
    difflib.SequenceMatcher.ratio,
    statistics.multimode,
]
CODE_ASKS = ["Explain what this does, step by step, and name its edge cases.", "Port this to Rust, with tests."]
PAGES = "assert binary break class comparisons context-managers dict exceptions for lambda power try".split()
ASKS = """Write a sonnet about a lighthouse keeper's last night on duty.
Plan a three-day walking trip in the Dolomites for two beginners, as a table.
What are the arguments for and against a four-day working week? Be even-handed.
Write a cover letter for a junior post at a botanical garden.
Explain how a heat pump works, and when it stops being worth it.
Write a dialogue between a customs officer and a traveller who carries a very large cheese.
Give me a week of vegetarian dinners for four, with a shopping list.
Why did the Bronze Age palace economies of the eastern Mediterranean collapse?
Write a SQL schema for a small library, with five example queries.
Describe the rules of cricket to someone who knows only baseball.
Draft the minutes of an invented meeting of an allotment association, in JSON.
How do vaccines train the immune system? Use no jargon.
Write a bash script that renames photos by the date they were taken, and explain it.
Invent a card game for three players and write out its rules.
Compare merge sort, quicksort and heapsort for an exam answer.
Write a eulogy for a much-loved, badly behaved dog.
What should I check before buying a twenty-year-old sailing boat?
Explain the Monty Hall problem in three different ways.
Write a limerick for each planet.
Give a short history of the metric system.
My sourdough is dense and gummy. What might be wrong?
Write an HTML page with CSS for a village bakery.
Translate "the early bird catches the worm" into ten languages and gloss each.
Say only yes or no: is 1,001 a prime number?
What is the capital of Australia?
Write a product review of a time machine that only goes ten minutes forward.
Explain double-entry bookkeeping with a lemonade stand.
List twenty names for a racehorse owned by an accountant.
How does public-key encryption work? Use a paint-mixing picture, then the real arithmetic.
Write the opening chapter of a detective novel set on a canal barge.
What are tides, and why are there two a day?
Write a LaTeX beamer slide deck of four slides on Bayes' theorem.""".splitlines()
THOUGHT = """How many positive integers under 1,000 have digits that add up to 12?
A ladder of 5 m leans on a wall and its foot slides away at 0.3 m/s. How fast does the top fall when the foot is 3 m out?
Prove that the square root of 6 is irrational.
Five friends sit round a table. Ann won't sit by Bob, and Cy must sit by Dee. How many seatings are there?
What is the last digit of 7 to the power 2,026?
A tank fills in 6 hours by one pipe and empties in 9 by another. It is a third full. When is it full?
Find all real x with x^4 - 5x^2 + 4 = 0, and check them.
Two dice are thrown until the sum is 7 or 11. What is the expected number of throws?
Is it cheaper to rent at 1,400 a month or buy at 300,000 with a 5% loan over 25 years? State assumptions.
Write a function that finds the longest palindrome in a string in linear time.
Three boxes are labelled apples, pears and mixed, all wrongly. How many fruits must I draw to mend the labels?
What is the integral of x e^(-2x) from 0 to infinity?
A train leaves at 14:47 and takes 3 h 38 min, crossing one time zone eastward. When does it arrive?
How many trailing zeros has 250 factorial?
Balance the equation for burning octane and give the mass of CO2 from one litre.
In how many ways can a 2 by 10 board be tiled with dominoes?
Which is larger, 2^300 or 3^190?
A rope round the equator is made 1 m longer and lifted evenly. How high does it stand?
Find the bug: for (int i = 0; i <= n; i++) sum += a[i] / n;
What day of the week was 20 July 1969? Work it out.""".splitlines()


def languages():
    return [(f"In {name} only: {topic}.", False) for topic in TOPICS for name in LANGUAGES]


def english():
    """Each with whether the model thinks first."""
    code = [f"{ask}\n\n```python\n{inspect.getsource(f)[:2000]}```" for ask in CODE_ASKS for f in CODE]
    pages = [f"Rewrite this page for a beginner, with examples.\n\n{topics[name][:2000]}" for name in PAGES]
    return [(text, False) for text in code + pages + ASKS] + [(text, True) for text in THOUGHT]
