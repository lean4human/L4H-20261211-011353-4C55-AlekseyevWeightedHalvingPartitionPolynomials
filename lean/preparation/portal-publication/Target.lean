import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    let steps : Composition n → List (ℕ × ℕ) :=
      fun c => (n :: c.blocks).zip c.blocks
    let partitions : Finset (Composition n) :=
      Finset.univ.filter fun c =>
        (steps c).all (fun step =>
          decide (step.2 = step.1 / 2 ∨ step.2 = (step.1 + 1) / 2)) = true
    let weight : ℕ → Polynomial ℤ := fun r => Polynomial.X ^ r
    let partitionWeight : Polynomial ℤ :=
      partitions.sum fun c =>
        weight ((steps c).countP fun step => decide (step.1 = 2 * step.2))
    if n = 0 then partitionWeight = 1
    else
      let positions : Finset (Fin n) := Finset.univ
      let expansions : Finset (Fin n → Fin 3) :=
        Finset.univ.filter fun e =>
          positions.sum (fun j => (e j).val * 2 ^ j.val) = n - 1
      let ones : (Fin n → Fin 3) → Finset (Fin n) → ℕ :=
        fun e indices => (indices.filter fun j => (e j).val = 1).card
      let below : ℕ → Finset (Fin n) :=
        fun k => positions.filter fun j => j.val < k
      let atOrAbove : ℕ → Finset (Fin n) :=
        fun k => positions.filter fun j => k ≤ j.val
      let cuts : (Fin n → Fin 3) → Finset ℕ :=
        fun e => (Finset.range (n + 1)).filter fun k =>
          0 < k ∧
            ((atOrAbove k).filter (fun j => (e j).val = 2)).card = 0 ∧
            1 + (below k).sum (fun j => (e j).val) +
              (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k)) = k
      let sternWeight : Polynomial ℤ :=
        expansions.sum fun e => weight (ones e positions)
      let omitted : Polynomial ℤ :=
        (expansions.filter fun e => (cuts e).card = 0).sum fun e =>
          weight (ones e positions)
      let exponentChange : Polynomial ℤ :=
        expansions.sum fun e =>
          (cuts e).sum fun k => weight (ones e positions) - weight (ones e (below k))
      sternWeight - partitionWeight = omitted + exponentChange
