/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Primorial.SieveOfAtkin

open Primorial

private def isPrimeNaive (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec go (d : ℕ) : Bool :=
      if d * d > n then true
      else if n % d == 0 then false
      else go (d + 1)
    termination_by n + 1 - d
    decreasing_by
      have hd : d ≤ d * d := Nat.le_mul_self d
      omega
    go 2

private def naivePrimes (L : ℕ) : List ℕ :=
  (List.range (L + 1)).filter isPrimeNaive

#eval show IO Unit from do
  for L in [100, 1000, 10000] do
    let ps := sieveOfAtkin L
    let ok := ps == naivePrimes L
    IO.println s!"L = {L}: count = {ps.length}, matches trial division = {ok}"
  for L in [100000, 1000000] do
    let t0 ← IO.monoMsNow
    let L' := L + (t0 - t0)
    let ps := sieveOfAtkin L'
    let len := ps.length
    let last := ps.getLast?
    let t1 ← IO.monoMsNow
    IO.println s!"L = {L'}: count = {len}, last = {last}, elapsed = {t1 - t0} ms"
