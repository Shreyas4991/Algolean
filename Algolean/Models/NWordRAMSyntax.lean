/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.NWordRAM
public import Algolean.Models.WordRAMSyntax

/-!
# Notation for nondeterministic Word-RAM programs

Start a program with `do [NWordRAM w k]`. The block opens `NWordRAM` and enables
`Prog` notation locally. It supports the register notation, comparisons, branches,
and loops of `WordRAM`.
`guess dst` writes one arbitrary `w`-bit word to `dst` and returns `Unit`.

```lean
example : Prog (NWordRAM 8 2) Unit := do [NWordRAM 8 2]
  guess 0
  1 ←ᵣ imm[5]
  ifₚ 0 <ᵣ 1 then
    inc 0
  else
    guess 0
```

Nested blocks open the namespace of their own model. Use `open scoped NWordRAM`
for standalone instruction notation outside a block.
-/

@[expose] public section

namespace Algolean.Algorithms.NWordRAM

open WordRAM (BinOp CmpOp UnOp)

open scoped WordRAM.Internal in
declare_ram_notation

/-- Guess one word into the destination register. -/
scoped notation:10 (name := ramGuess) "guess " dst:max => NWordRAM.guess dst

end Algolean.Algorithms.NWordRAM
