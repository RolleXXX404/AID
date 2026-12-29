"""Documentation is checked by content, including non-standalone clauses."""

import unittest
from unittest.mock import patch

from verification import doccheck


class GuideTests(unittest.TestCase):
    def test_examples_are_not_positional(self):
        names = ('proc accept_cqe(', 'proc pick_ready(', 'all i in 4..64')
        good = doccheck.examples('../README.md', *names)
        with patch.object(doccheck, 'snippets', return_value=list(reversed(good))):
            self.assertEqual(doccheck.examples('../README.md', *names), good)
        for blocks in (good[:2], good + (good[2],), good + ('unreviewed()',), (good[0] + good[1], good[2])):
            with (
                self.subTest(count=len(blocks)),
                patch.object(doccheck, 'snippets', return_value=blocks),
                self.assertRaises(ValueError),
            ):
                doccheck.examples('../README.md', *names)

    def test_summary_cannot_drop_a_word_and_prefix_cannot_be_weakened(self):
        brief = doccheck.examples('../README.md', 'proc accept_cqe(', 'proc pick_ready(', 'all i in 4..64')[
            -1
        ]
        _, full, prefix = doccheck.examples(
            'postconditions.md', 'proc clamp(', 'proc copy(', 'all i in 0..TRIES'
        )
        with self.assertRaisesRegex(ValueError, 'changed a word'):
            doccheck.family_examples(brief.replace('4..64', '4..63'), full, prefix)
        with self.assertRaisesRegex(ValueError, 'history example'):
            doccheck.family_examples(brief, full, prefix.replace('i + 2', 'i + 3'))
