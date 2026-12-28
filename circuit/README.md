# The frozen circuit

| File | Content |
|---|---|
| `circuit.kmb` | The frozen file (binary kickmix format). SHA-256 `2492e308829fde65fcadddbd2b2ae4130aaebf2aa4a720c24fd2f2cc0a3857d4` |
| `circuit.kmx` | The same circuit as text, converted with the kickmix library. SHA-256 `66eb1263480836dd05677d0ba81ae148fbaae69f93aa29efb4ef06d6347c40b8` |
| `SHA256SUMS` | Both digests, for `sha256sum -c` |
| `segments.tsv` | Line ranges of the segments of the Lean data, with the SHA-256 of each |

The circuit computes a fixed-point arcsine on 25-bit codes: it adds a table value of `y` to `b` modulo 2^25.
Qubits 0–24 hold `y`, qubits 25–49 hold `b`, both with the least significant bit first; qubits 50–107 are ancillas that
start and end at zero. Lines are counted from 0. Lines 0–51 of the text declare the registers; lines 52–53,707 are the
38,376 instructions, where a conditional phase in brackets takes three lines.

To convert the binary file yourself, install kickmix and run `python3 scripts/kmb2kmx.py circuit/circuit.kmb out.kmx`.
