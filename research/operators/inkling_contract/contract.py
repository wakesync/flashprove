"""inkling2-mini-text-contract/v1: the frozen constants of experiments/20261202-253-inkling-contract/PREREG.md.

Pure data. Both the oracle and the candidate read these constants; neither reads the other's code."""

NAME = "inkling2-mini-text-contract/v1"

REVISIONS = {
    "stock": ("thinkingmachines/Inkling-2-Mini", "ed40e7da625f594fc9c4990f5f66be24873c22d7"),
    "edit": ("OpenUncensored/Inkling-2-Mini-Uncensored", "748f78ee942acf376d4e11eac92f6c3034c84ddb"),
}
PINNED_FILES = ["config.json", "hf_quant_config.json", "tokenizer.json", "tokenizer_config.json",
                "special_tokens_map.json", "generation_config.json", "chat_template.jinja"]

# text request
USER_TEXT = "Name three primary colors."
EFFORT_TEXT = "Thinking effort level: 0"  # reasoning_effort "none" -> 0.0 -> "0" (template emit_thinking_effort)
SEGMENTS = [  # (kind, text): special markers and plain spans, in order
    ("special", "<|message_system|>"), ("special", "<|content_text|>"), ("text", EFFORT_TEXT),
    ("special", "<|end_message|>"),
    ("special", "<|message_user|>"), ("special", "<|content_text|>"), ("text", USER_TEXT),
    ("special", "<|end_message|>"),
    ("special", "<|message_model|>"),  # generation prefix: contract choice
]
MAX_POSITIONS = 1024

# head
N_GENUINE = 200058
N_PADDED = 201024
EOS = 200006
LOGIT_CAP = 30.0

# routing
# Lowest-index routing ties are our contract choice, not a rule established by either source.
TOP_K = 8
ROUTE_SCALE = 8
ROUTE_W_EXP = 13  # integer routing weights at 2^13 (PR #230 step 4)

# expert activation
GATE_CAP = 4.0
UP_CAP = 25.0

# #230 integer slice
WEIGHT_MAX = 4095
CELL_MAX = 2047
EM_CAP = 9
KEY_EXP = 8
E_A, E_B = 9, 7

# convolution
K_CONV = 4

# loop
N_LAYERS = 24
LOOP_START, LOOP_END, N_PASSES = 6, 18, 3
BLOCK = 6
N_SLOTS = N_LAYERS + (N_PASSES - 1) * (LOOP_END - LOOP_START)
