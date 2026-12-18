# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Results of the published plans, which spare checks. No program follows from them."""

# The pin of each batch program, once klv keep has passed it, by the name of the parameters in examples/.
PINS = {
    "fastest": (
        "0d9a65c4fcd65f8b89f8ab7905332ce3b8949b676e781527cf3b6c614f713ca0",
    ),
    "fastest-packed": (
        "518b7be98b6b124784f68808a4bcd93b1acdbc66f9c1e7197288bb779851ac06",
    ),
    "fastest-classifier": (
        "f30140fd62cbe19096e7f2f4a5f24d2decaeb67f0f29c05b0cdc79b66a34b98a",
    ),
    "fastest-quiet": (
        "2a1348a462fa922297081d8df04c00c1a3d53fa7853e3ac3345681b6ad9ba421",
    ),
    "fastest-8K": (
        "bf5a49466af752ba8833de094ce567bc3d227863502e09e7948a5c37482ff400",
        "4ea01436217f69fcff2cb28bc3a64a6b65a3a0a19612a7b53b10fac3098a67fa",
        "aa8b5dc7e409d7d384f9a946e7ec8b1458ef669e06c9fb905387052710824512",
        "3123298b9bc7eacbff40747c7108fef033133b65c2c5fc8ba1cc550f0517e36d",
    ),
    "fastest-8K-classifier": (
        "aab91bd5708d59ec7d355ec1e7330e405c4dbbf9869d35ca273a332e467dbfc1",
        "68b050ea222911cb31605129522184850a06daa0c604e6632af7c2f471926a7f",
        "e79fd7fe1c1317b1415e30fc0431800cc5a57864dde0d557972cf94e1a0b1c1a",
        "e7eff304db1aa681561f984c5c6ffce7e5ef20f793bfcfcafe6e1a754983288a",
    ),
    "fastest-8K-packed": (
        "24b43833699fcc5e6a0ae842b27f8328d4cacbaa29f0a643a4936478d3bff88d",
        "01794602d9b713f2efcd3a506caf8314436fb38eb6e78e691fc9a3b64e70a47f",
        "a44a60acfbe195db977c619b0cba1942c9cff5794b8891f2e895bd0d795f1f74",
        "9513404ba41f284c074ce2a7a0434a20e535ed26c4d366535ac70518ec41588c",
    ),
    "fastest-256K": (
        "55d9f24c07a4203ef0113c58f76016b207b66d9cfd93d614824396325127afe6",
        "82927b99d844b8375933b79096f36f9cea6afe664f0b3d41eca7fadc16c6015f",
        "4a3ba4fb0f6e23a62472d0b5b14044f4ae12d0187ac5eb369bdf6d385723cd9f",
        "21b4b3df5071b851879926ed59464b3f2117b9955aa4be0d6436ae6da9af2ae0",
        "103281395f33088373fe21a2365d3ba3ad4b1d2a466f60c2d9d23829a17933f9",
    ),
    "bf16": (
        "4a3c8b41dbd3b7b18a9d368df62ebce08a466a961fc01742b72df5ed5aa7b772",
    ),
    "bf16-packed": (
        "5a6e3e02e49425aa126814cdd540f6cf430f622c015e60bdf94966aa844eef7b",
    ),
    "bf16-classifier": (
        "318170e31368bbf1cb28f7a19130d64299c4f58af91439bd984023e1bb1d289d",
    ),
    "bf16-4K-classifier": (
        "050b6f07ef83c64c8b00e313fa7a492aa2bb9ff3407512af18439bbb9629f10f",
        "c4a756dc0cd3c7df01fefaf71413ee0104dbb236ba95e484adb6c5f7a649396c",
        "de441880ecdd3e2c0c15bb8380e4f152a86147da931bfd9215ac82e1e883ff2c",
    ),
    "bf16-8K": (
        "11aa0e339542acf60e9f01468fec5a24da325d79e99f7d5f43028243e9578487",
        "7c510605644ae096c24fbd1f75cb7d3400a11449ff66cfbc902fd0e56275f224",
        "a3a4913fd47b25efd6ad9a1df2f7deac0699deffbb1616de7942b622ee9e2b5e",
        "8abbc5786ba9ee2a5bd7ec6041f37c6c9be8611f622ad443b38add92af9d37a7",
    ),
    "bf16-8K-packed": (
        "c220aa0d9d3cf94296d9150c46a836b4449a39c1c4fa738624cbe25b8966d46e",
        "db0b1e5f899b7e40c86f8490290f1c475df6320246564afa11330e1c18971723",
        "245b25545db058806f316b61d8dacf796e7396fe90bc6f2f5736dcb992215b09",
        "db0c93c21b42c241af63166d34e493ada394452481c11da80a6f113ff28e69f1",
    ),
    "bf16-alone": (
        "5343084e1039dde59e96533d162e8e7468fa15bf8e8a4f3084f633a396d8d294",
    ),
    "bf16-8K-alone": (
        "64d15dfce91d7fd40c59d0dbb84bed12552b3510a2e573d493dc7058d7efb2b2",
        "42936cdb9afadb1a36016bb2f8d6e0ffa82558e873b18dc32c55728ff15b8f26",
        "abf04025feb42bfad0a7ec8cb7f055d571528732b720d808cd90107fa4c05a90",
        "6d8a70fea760f63aff2a8d1ec0c5ba4e95a08c1fdc9913741414d34d6f6c2796",
    ),
    "hidden-bf16": (
        "cfe6db1ba072318ceac70efa1586520cfa28d98c93589c65a049b9cf473300ed",
    ),
    "hidden-bf16-8K": (
        "057e6ecce5f9b2c8fde0152b59dc16de0802baa1b9af674ccbccaed4bb452ad3",
        "49a4afb884e1059bcf964ab094af9a4139797ddd2cacc42598960feb88493fac",
        "43ebf8bb40ad71b998f47038290bf7edb4a4ed31063e4470bfa40ea1122b56e9",
        "4e5c9f935766ff4baa37c6b1c1c425e98e4c2e9e7909031af31d2af84ad8ed86",
    ),
    "hidden": (
        "38ddf3e91ade9a2de0f6f9c8b7ce757dfb63a03c99ef16074ebf84e43d23c497",
    ),
    "hidden-8K": (
        "fbefd07312f3fd67a717d5758f4e6d4c571a4ed830f992a777e1130a60d05505",
        "121a44e1b08b0914a77c1297a7c6edb1300a58e73cc21695ca1b3c86b56f9d5e",
        "d3fe1460b8436d8672b1abd576c7ec837fc5473f6d2f5ec983f0d81e4db17fd2",
    ),
    "hidden-128K": (
        "7a625a3fdde79ab4473ddd8ca426655c4a694afbe025022321624a204d820a28",
        "f543661a61354b3e766f815311229ad8d94621f1673482a7c3a7da3aa3f9ba57",
        "b29b18fb870b85bad264ab1da42c310681ecb40ef459049e75b794e7c230e225",
        "8922db6ed6a6557746470b69982e3cc56626757108a8b031a1162fa9af0d3de1",
    ),
    "long-bf16": (
        "0cbbf5d65659d0f266320640d954a9cef6380f93bef203e0a9db13475efe1a3f",
        "80a15f31a53b1442710f261a158f8ebdd32573b50c9f76c0f1a3c89d17045db0",
        "d33ba9532fb4238779448b78b908c41d4d1f8d9e67af5fe1bb3c3e31cab62e04",
        "4b8ed9d63f85c3821bf71f0cc0dbbe680a3da6535e7ef7ac16737897ba8fc525",
        "c25d0d974a5ee5b13113640c4cf1640699a0f320a0f6fec88389826d9c239601",
        "7c9430cfe2f4a2bbd993651ce3052a18b871b04834c5350ad89196e9394cde0f",
        "c4cdadf025fdcece6b36e23cb5ced6449d1f7fc75655d85d01723a49a673943b",
        "6bb631a5f8efc5d8a0a152a81ba5b0ca46fa4c0873c68435d0cf838b33ba3f5c",
    ),
}

# The digests of these plans' settings at ten bits, which have passed functions/ints/outcomes.py.
SETTINGS = (
    "643d96a76fb117cdfddda324ad7a17c961492ceb6f1928cb9d49e6bbbf4b6304",
)
# What klb says of their layouts, by the start of a digest of what it is asked (moves/layout.py).
LAID = {
    key: laid
    for laid, keys in {
        "0a534dc318bd57c3b1041cc21e191e2b2e17c2d45e3a3265ac62c33d3583d333": "6e9411be096dc60d",
        "6ea6cfe4da1489ad9216b43a106af8af75be4cc2f688eb02da7dc3ad3fd4060f": "884296aa4a67453b 9f15bceedfd4960a a297530da62c98cb",
        "f6b65c036f93080faae1edbb5edb9241610a64d619d1188e5775c09547d1b3cb": (
            "c2781831e294a661 c15b271a8b26f375 bc71c5355b1939e6 be59cd1435895d83 e2dca8925f082d64 "
            "e31042f1dd56e28a f2d57a151a4d90b5 f4302ba9a996a125"
        ),
        "0af77926d4faac524c4740affa34fa14efd89cbe303fe4c07672384fda61b648": "0409a091a0667333 d2c64b536c2279a6 f59169840829265e",
        "1b9d972345f1298178445740c8819e250972981cc6f27bc70c3b16022b5b2290": (
            "1dcdf9c9d55992b3 4c25b432742ff76b 5d391c174a354645 626a7a40a7d5b28b 70636f49c24770c7 "
            "80480acfa7f72b39 c51e83e86f47c5e2 c5d9bc262eba7ed4 d6781c0aac74571e c5645ed08bd5b0c9 "
            "e905829a51f3cef1"
        ),
        "80e02a2ad597c1d077ba8a34533dd5dbe9835e375c60b8c31b3f9011e7e6c6a8": "57b3254d2c67f64e",
        "b6d9596dd87a7f6f9d9ec9e2f5e98cd8049b4c7d3413ecc89c8b751efc7c62f6": "31bfebbb45c3d8f0 7e9c950432b7de80 be4de91ef8c89c3e d64b0949bca3827a",
        "5f82e7af047d9bafccd292c3fb1523e76fbba14cf59d1bf4dffce0e5bc8e158e": "1540669419cfc348 54bd88f9b67d7958 84975f8d513e8f20 8f3df8f9002aef3d",
        "817241ef2b50719d182d8d87306846f9129faf91a1c273ccbf1b249937fa8a5c": "091dd0aee294863b 946c0897e83639d6 a6666514b5ab0282 b5ae260b3ea3e693",
        "6b42aef7a6f28a2aa5653989a655a6fc4bf59dd7982a72d9afe64f841c907c70": "8e4262a535123569",
    }.items()
    for key in keys.split()
}
# The pins of twins, once klo keep has passed them.
APART = {
    "fastest twin": "0e2ac1fa823a58230eef6e59add53ef73f8e38c4c3cf119aec4569ca709608a8",
    "bf16 twin": "741afe9dd7b12bf585294c6b95dfdc9f86954eba4ff84c2ab196f840048969be",
    "bf16-alone twin": "c008a2117ff00dacc329eff1720558759d462d2240c81f266d1858b82831a2d8",
    "hidden-bf16 twin": "dec9411e29846cdb201285bcb20dd320044ebc266de7162c66cfd4a651d5bf23",
    "hidden twin": "2c33a195b3774968013af69023f8e1821fa9a0a73cfa43c50b15f989604eebaa",
    "hidden-8K twin": "8fef1547617b549400eab52f49f60628bae2c7c415a43eb8624b9d90e85fb31d",
    "hidden-128K twin": "d8e70290bd62b947f4987ac25eeb4d70b12c936503120facbc5c05abd4b30d2d",
}
