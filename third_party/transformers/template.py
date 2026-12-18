# Copyright 2024 The HuggingFace Team. All rights reserved.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Adapted from Hugging Face transformers 4.57.6, utils/chat_template_utils.py. Licence: Apache-2.0, see LICENSE.
# Modified by Anthropic PBC, December 2026, under the licence above: cut to what one chat without tools needs.
# For run/text.py.

import json

from jinja2 import TemplateError, nodes
from jinja2.ext import Extension, loopcontrols
from jinja2.sandbox import ImmutableSandboxedEnvironment


class Generation(Extension):
    tags = {"generation"}

    def parse(self, parser):
        next(parser.stream)
        return nodes.Scope(parser.parse_statements(["name:endgeneration"], drop_needle=True))


def refuse(why):
    raise TemplateError(why)


room = ImmutableSandboxedEnvironment(trim_blocks=True, lstrip_blocks=True, extensions=[loopcontrols, Generation])
room.filters["tojson"] = lambda x, ensure_ascii=False, indent=None, separators=None, sort_keys=False: json.dumps(
    x, ensure_ascii=ensure_ascii, indent=indent, separators=separators, sort_keys=sort_keys
)
room.globals["raise_exception"] = refuse


def rendered(source, messages, names, now):
    """The messages by the chat template in source, with thinking off."""
    return room.from_string(source).render(
        messages=messages,
        add_generation_prompt=True,
        enable_thinking=False,
        tools=None,
        documents=None,
        **names,
        strftime_now=now.strftime,
    )
