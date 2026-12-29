/- Fast kernel evaluation of R1212.Search on wide bitsets. -/
module

public import Extension.Data

@[expose] public section

namespace RamseyIncrement.Extension.Fast

open R1212

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
def jump (x a d : ℕ) : ℕ :=
  if x < 2 ^ (a+d) then a else a+d

def ilog (x : ℕ) : ℕ :=
  if x < 2 ^ 2048 then
    let a10 := jump x 0 1024
    let a9 := jump x a10 512
    let a8 := jump x a9 256
    let a7 := jump x a8 128
    let a6 := jump x a7 64
    let a5 := jump x a6 32
    let a4 := jump x a5 16
    let a3 := jump x a4 8
    let a2 := jump x a3 4
    let a1 := jump x a2 2
    let a0 := jump x a1 1
    a0
  else x.log2

variable (row : ℕ → ℕ)

/-- Grow `S` greedily from the top bits of `Q`, removing each chosen vertex and
its neighbours from `Q`. -/
def greedy : ℕ → ℕ → ℕ → ℕ
  | 0, _, S => S
  | f + 1, Q, S =>
      if Q == 0 then S else
        greedy f (Q ^^^ (Q &&& (row (ilog Q) ||| (2 ^ ilog Q)))) (S ||| (2 ^ ilog Q))

/-- The union of `c` greedy colour classes of `U`. -/
def colourUnion : ℕ → ℕ → ℕ → ℕ
  | 0, _, L => L
  | c + 1, U, L =>
      let S := greedy row 256 U 0
      colourUnion c (U ^^^ S) (L ||| S)

/-- Run `sub` on `R ∩ N(v)` for the bits `v` of `B`, top bit first, removing
each `v` from `R` and `B` afterwards. -/
def loopBits (sub : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, R, B =>
      if B == 0 then true else
        sub (R &&& row (ilog B)) &&
          loopBits sub f (R ^^^ (R &&& (2 ^ ilog B))) (B ^^^ (2 ^ ilog B))

/-- `noClique row t P = true` means that `P` has no `t`-clique. -/
def noClique : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, P =>
      if P == 0 then true else
        let L := colourUnion row t P 0
        let B := P ^^^ (P &&& L)
        if B == 0 then true else loopBits row (noClique t) 256 P B




def branchArgs : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, R, B =>
      if B == 0 then [] else
        (R &&& row (ilog B)) :: branchArgs f (R ^^^ (R &&& 2 ^ ilog B)) (B ^^^ 2 ^ ilog B)


end RamseyIncrement.Extension.Fast
