import Target

private lemma sum_binary_digits (M x : ℕ) (hx : x < 2 ^ M) :
    (Finset.range M).sum (fun t => ((x / 2 ^ t) % 2) * 2 ^ t) = x := by
  induction M generalizing x with
  | zero =>
    simp at hx ⊢
    omega
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 < 2 ^ M := by
      rw [pow_succ'] at hx
      omega
    have hrec := ih (x / 2) hdiv
    have hshift :
        (Finset.range M).sum (fun t => ((x / 2 ^ (t + 1)) % 2) * 2 ^ (t + 1)) =
        2 * (Finset.range M).sum (fun t => (((x / 2) / 2 ^ t) % 2) * 2 ^ t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t _
      have h1 : x / 2 ^ (t + 1) = (x / 2) / 2 ^ t := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [h1, pow_succ']
      ring
    rw [hshift, hrec]
    simp only [pow_zero, Nat.div_one, mul_one]
    omega

private lemma binary_digit_eq_of_sum {M : ℕ} (f : ℕ → ℕ) (hf : ∀ t < M, f t < 2)
    (t : ℕ) (ht : t < M) :
    (((Finset.range M).sum (fun s => f s * 2 ^ s)) / 2 ^ t) % 2 = f t := by
  induction M generalizing f t with
  | zero => omega
  | succ M ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hshift :
        (Finset.range M).sum (fun s => f (s + 1) * 2 ^ (s + 1)) =
        2 * (Finset.range M).sum (fun s => f (s + 1) * 2 ^ s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [pow_succ']
      ring
    rw [hshift]
    cases t with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      have hf0 := hf 0 (Nat.zero_lt_succ M)
      omega
    | succ t' =>
      have hlt : t' < M := Nat.lt_of_succ_lt_succ ht
      have hdiv : (2 * (Finset.range M).sum (fun s => f (s + 1) * 2 ^ s) + f 0) / 2 ^ (t' + 1) =
          ((Finset.range M).sum (fun s => f (s + 1) * 2 ^ s)) / 2 ^ t' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hf0 := hf 0 (Nat.zero_lt_succ M)
        congr 1
        omega
      rw [hdiv]
      exact ih (fun s => f (s + 1)) (fun s hs => hf (s + 1) (Nat.succ_lt_succ hs)) t' hlt

private lemma telescope_pow (b : ℕ → ℕ) (m : ℕ)
    (hb : ∀ j < m, b (j + 1) = b j / 2 ∨ b (j + 1) = (b j + 1) / 2)
    (hpos : ∀ j ≤ m, 1 ≤ b j) :
    (Finset.range m).sum (fun j => (b j + 1 - 2 * b (j + 1)) * 2 ^ j) +
      (b m - 1) * 2 ^ m = b 0 - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := hb m (Nat.lt_succ_self m)
    have hpm : 1 ≤ b m := hpos m (Nat.le_succ m)
    have hpm1 : 1 ≤ b (m + 1) := hpos (m + 1) (le_refl _)
    have hle : 2 * b (m + 1) ≤ b m + 1 := by omega
    have hcomb : (b m + 1 - 2 * b (m + 1)) * 2 ^ m + (b (m + 1) - 1) * 2 ^ (m + 1) =
        (b m - 1) * 2 ^ m := by
      rw [pow_succ]
      have h1 : (b m + 1 - 2 * b (m + 1)) + 2 * (b (m + 1) - 1) = b m - 1 := by omega
      calc (b m + 1 - 2 * b (m + 1)) * 2 ^ m + (b (m + 1) - 1) * (2 ^ m * 2)
          = ((b m + 1 - 2 * b (m + 1)) + 2 * (b (m + 1) - 1)) * 2 ^ m := by ring
        _ = (b m - 1) * 2 ^ m := by rw [h1]
    rw [add_assoc, hcomb]
    exact ih (fun j hj => hb j (Nat.lt_succ_of_lt hj)) (fun j hj => hpos j (Nat.le_succ_of_le hj))

private lemma telescope_lin (b : ℕ → ℕ) (m : ℕ)
    (hb : ∀ j < m, b (j + 1) = b j / 2 ∨ b (j + 1) = (b j + 1) / 2)
    (hpos : ∀ j ≤ m, 1 ≤ b j) :
    (Finset.range m).sum (fun j => b j + 1 - 2 * b (j + 1)) + b m +
      (Finset.range m).sum (fun j => b (j + 1)) = b 0 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := hb m (Nat.lt_succ_self m)
    have hpm : 1 ≤ b m := hpos m (Nat.le_succ m)
    have hpm1 : 1 ≤ b (m + 1) := hpos (m + 1) (le_refl _)
    have hle : 2 * b (m + 1) ≤ b m + 1 := by omega
    have hih := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj)) (fun j hj => hpos j (Nat.le_succ_of_le hj))
    omega

private lemma cuts_card_le_one {n : ℕ} (e : Fin n → Fin 3) :
    ((Finset.range (n + 1)).filter fun k =>
      0 < k ∧
        (((Finset.univ : Finset (Fin n)).filter fun j => k ≤ j.val).filter
          (fun j => (e j).val = 2)).card = 0 ∧
        1 + ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k).sum (fun j => (e j).val) +
          ((Finset.univ : Finset (Fin n)).filter fun j => k ≤ j.val).sum
            (fun j => (e j).val * 2 ^ (j.val - k)) = k).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hk₂ hk₁ (Ne.symm hne) (by omega)
  have hf_le : ∀ j : Fin n,
      (if j.val < k₂ then (e j).val else (e j).val * 2 ^ (j.val - k₂)) ≤
      (if j.val < k₁ then (e j).val else (e j).val * 2 ^ (j.val - k₁)) := by
    intro j
    split_ifs with h2 h1 h1
    · exact le_refl _
    · exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · omega
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum_eq : ∀ k : ℕ,
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k).sum (fun j => (e j).val) +
      ((Finset.univ : Finset (Fin n)).filter fun j => k ≤ j.val).sum
        (fun j => (e j).val * 2 ^ (j.val - k)) =
      (Finset.univ : Finset (Fin n)).sum
        (fun j => if j.val < k then (e j).val else (e j).val * 2 ^ (j.val - k)) := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < k)]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_filter] at hj
      simp [hj.2]
    · refine Finset.sum_congr ?_ ?_
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      · intro j hj
        simp only [Finset.mem_filter] at hj
        simp [hj.2]
  have hle :
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k₂).sum (fun j => (e j).val) +
      ((Finset.univ : Finset (Fin n)).filter fun j => k₂ ≤ j.val).sum
        (fun j => (e j).val * 2 ^ (j.val - k₂)) ≤
      ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k₁).sum (fun j => (e j).val) +
      ((Finset.univ : Finset (Fin n)).filter fun j => k₁ ≤ j.val).sum
        (fun j => (e j).val * 2 ^ (j.val - k₁)) := by
    rw [hsum_eq k₂, hsum_eq k₁]
    exact Finset.sum_le_sum (fun j _ => hf_le j)
  omega

private lemma sum_fin_below_eq_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k).sum (fun j => f j.val) =
    (Finset.range k).sum f := by
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨⟨m, Nat.lt_of_lt_of_le hm hk⟩, by simp [hm], rfl⟩
  · intro _ _
    rfl

private lemma sum_fin_atOrAbove_eq_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j => k ≤ j.val).sum (fun j => f (j.val - k)) =
    (Finset.range (n - k)).sum f := by
  refine Finset.sum_bij (fun j _ => j.val - k) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨⟨k + t, by omega⟩, ?_, by simp⟩
    simp
  · intro _ _
    rfl

private lemma sum_fin_univ_split {n k : ℕ} (_hk : k ≤ n) (f : Fin n → ℕ) :
    (Finset.univ : Finset (Fin n)).sum f =
    ((Finset.univ : Finset (Fin n)).filter fun j => j.val < k).sum f +
    ((Finset.univ : Finset (Fin n)).filter fun j => k ≤ j.val).sum f := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < k)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private lemma list_sum_eq_range_sum (l : List ℕ) :
    l.sum = (Finset.range l.length).sum (fun i => l.getD i 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, add_comm]

private lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma zip_cons_all_iff (n : ℕ) (l : List ℕ) (p : ℕ × ℕ → Bool) :
    ((n :: l).zip l).all p = true ↔
      ∀ i < l.length, p ((if i = 0 then n else l.getD (i - 1) 0), l.getD i 0) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hlen : ((n :: l).zip l).length = l.length := by simp
    have hmem : ((n :: l).zip l)[i]'(by omega) ∈ (n :: l).zip l := List.getElem_mem _
    have hp := h _ hmem
    rw [List.getElem_zip] at hp
    have h2 : l[i] = l.getD i 0 := (list_getD_eq_getElem hi).symm
    have h1 : (n :: l)[i]'(by simp; omega) = if i = 0 then n else l.getD (i - 1) 0 := by
      cases i with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
        exact (list_getD_eq_getElem (Nat.lt_of_succ_lt hi)).symm
    rw [← h1, ← h2]
    exact hp
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hlen : ((n :: l).zip l).length = l.length := by simp
    have hil : i < l.length := by omega
    rw [List.getElem_zip]
    have h2 : l[i] = l.getD i 0 := (list_getD_eq_getElem hil).symm
    have h1 : (n :: l)[i]'(by simp; omega) = if i = 0 then n else l.getD (i - 1) 0 := by
      cases i with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
        exact (list_getD_eq_getElem (Nat.lt_of_succ_lt hil)).symm
    rw [h1, h2]
    exact h i hil

private lemma list_countP_eq_card_range (xs : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) :
    xs.countP p = ((Finset.range xs.length).filter fun i => p (xs.getD i (0, 0)) = true).card := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsplit : Finset.range (t.length + 1) =
        insert 0 ((Finset.range t.length).image (· + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases x with
      | zero => simp
      | succ y => simp
    rw [hsplit, Finset.filter_insert]
    have hnotmem : 0 ∉ (Finset.range t.length).image (· + 1) := by simp
    have himg : (((Finset.range t.length).image (· + 1)).filter fun i =>
        p ((a :: t).getD i (0, 0)) = true).card =
        ((Finset.range t.length).filter fun i => p (t.getD i (0, 0)) = true).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      rfl
    have hnotmem' : 0 ∉ ((Finset.range t.length).image (· + 1)).filter (fun i => p ((a :: t).getD i (0, 0)) = true) := by
      simp [hnotmem]
    by_cases hpa : p a = true
    · have h0 : p ((a :: t).getD 0 (0, 0)) = true := hpa
      rw [if_pos h0, Finset.card_insert_of_notMem hnotmem', himg, ← ih]
      simp [hpa, add_comm]
    · have h0 : ¬ p ((a :: t).getD 0 (0, 0)) = true := hpa
      rw [if_neg h0, himg, ← ih]
      simp [hpa]

private lemma zip_cons_countP_eq (n : ℕ) (l : List ℕ) (p : ℕ × ℕ → Bool) :
    ((n :: l).zip l).countP p =
      ((Finset.range l.length).filter fun i =>
        p ((if i = 0 then n else l.getD (i - 1) 0), l.getD i 0) = true).card := by
  rw [list_countP_eq_card_range]
  have hlen : ((n :: l).zip l).length = l.length := by simp
  rw [hlen]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hi
  have hiz : i < ((n :: l).zip l).length := by omega
  have hget : ((n :: l).zip l).getD i (0, 0) = ((n :: l).zip l)[i]'hiz := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiz]
    rfl
  rw [hget, List.getElem_zip]
  have h2 : l[i] = l.getD i 0 := (list_getD_eq_getElem hi).symm
  have h3 : (n :: l)[i]'(by simp; omega) = if i = 0 then n else l.getD (i - 1) 0 := by
    cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      exact (list_getD_eq_getElem (Nat.lt_of_succ_lt hi)).symm
  rw [h3, h2]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  dsimp only
  split_ifs with hn
  · subst hn
    have huniq : ∀ c : Composition 0, c = ⟨[], by simp, by simp⟩ := by
      intro c
      ext1
      cases h : c.blocks with
      | nil => rfl
      | cons a t =>
        have hpos : 0 < a := c.blocks_pos (by simp [h])
        have hsum := c.blocks_sum
        rw [h] at hsum
        simp at hsum
        omega
    let c0 : Composition 0 := ⟨[], by simp, by simp⟩
    have huniv : (Finset.univ : Finset (Composition 0)) = {c0} := by
      ext c
      simp [huniq c, c0]
    rw [huniv]
    rw [Finset.filter_singleton]
    have hcond : ((0 :: c0.blocks).zip c0.blocks).all (fun step =>
        decide (step.2 = step.1 / 2 ∨ step.2 = (step.1 + 1) / 2)) = true := by
      simp [c0]
    rw [if_pos hcond, Finset.sum_singleton]
    simp [c0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set positions : Finset (Fin n) := Finset.univ
    set expansions : Finset (Fin n → Fin 3) :=
      Finset.univ.filter fun e => positions.sum (fun j => (e j).val * 2 ^ j.val) = n - 1
    set ones : (Fin n → Fin 3) → Finset (Fin n) → ℕ :=
      fun e indices => (indices.filter fun j => (e j).val = 1).card
    set below : ℕ → Finset (Fin n) :=
      fun k => positions.filter fun j => j.val < k
    set atOrAbove : ℕ → Finset (Fin n) :=
      fun k => positions.filter fun j => k ≤ j.val
    set cuts : (Fin n → Fin 3) → Finset ℕ :=
      fun e => (Finset.range (n + 1)).filter fun k =>
        0 < k ∧
          ((atOrAbove k).filter (fun j => (e j).val = 2)).card = 0 ∧
          1 + (below k).sum (fun j => (e j).val) +
            (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k)) = k
    set steps : Composition n → List (ℕ × ℕ) := fun c => (n :: c.blocks).zip c.blocks
    set partitions : Finset (Composition n) :=
      Finset.univ.filter fun c =>
        (steps c).all (fun step =>
          decide (step.2 = step.1 / 2 ∨ step.2 = (step.1 + 1) / 2)) = true
    set weight : ℕ → Polynomial ℤ := fun r => Polynomial.X ^ r
    -- Step 1: reduce to partitionWeight = sum over sigma(expansions, cuts)
    have hreduce :
        expansions.sum (fun e => weight (ones e positions)) -
          ((expansions.filter fun e => (cuts e).card = 0).sum (fun e => weight (ones e positions)) +
           expansions.sum (fun e => (cuts e).sum fun k =>
             weight (ones e positions) - weight (ones e (below k)))) =
        expansions.sum (fun e => (cuts e).sum fun k => weight (ones e (below k))) := by
      have hsplit :
          expansions.sum (fun e => weight (ones e positions)) =
          (expansions.filter fun e => (cuts e).card = 0).sum (fun e => weight (ones e positions)) +
          (expansions.filter fun e => ¬ (cuts e).card = 0).sum (fun e => weight (ones e positions)) :=
        (Finset.sum_filter_add_sum_filter_not expansions _ _).symm
      have hinner :
          (expansions.filter fun e => ¬ (cuts e).card = 0).sum (fun e => weight (ones e positions)) =
          expansions.sum (fun e => (cuts e).sum fun k => weight (ones e positions)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro e _
        have hle : (cuts e).card ≤ 1 := cuts_card_le_one e
        by_cases hc : (cuts e).card = 0
        · rw [if_neg (not_not.mpr hc)]
          rw [Finset.card_eq_zero] at hc
          simp [hc]
        · rw [if_pos hc]
          have hcard1 : (cuts e).card = 1 := by omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨k, hk⟩
          rw [hk, Finset.sum_singleton]
      have hsub :
          expansions.sum (fun e => (cuts e).sum fun k =>
            weight (ones e positions) - weight (ones e (below k))) =
          expansions.sum (fun e => (cuts e).sum fun k => weight (ones e positions)) -
          expansions.sum (fun e => (cuts e).sum fun k => weight (ones e (below k))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro e _
        exact Finset.sum_sub_distrib _ _
      rw [hsplit, hinner, hsub]
      abel
    have hgoal_iff :
        partitions.sum (fun c => weight ((steps c).countP fun step => decide (step.1 = 2 * step.2))) =
        expansions.sum (fun e => (cuts e).sum fun k => weight (ones e (below k))) →
        expansions.sum (fun e => weight (ones e positions)) -
          partitions.sum (fun c => weight ((steps c).countP fun step => decide (step.1 = 2 * step.2))) =
        (expansions.filter fun e => (cuts e).card = 0).sum (fun e => weight (ones e positions)) +
          expansions.sum (fun e => (cuts e).sum fun k =>
            weight (ones e positions) - weight (ones e (below k))) := by
      intro h
      rw [h, ← hreduce]
      abel
    apply hgoal_iff
    rw [← Finset.sum_sigma expansions cuts (fun p => weight (ones p.1 (below p.2)))]
    -- Define the forward map from partitions to expansions.sigma cuts
    let bval (c : Composition n) (i : ℕ) : ℕ :=
      if i = 0 then n else c.blocks.getD (i - 1) 0
    let phi (c : Composition n) : (Σ _ : Fin n → Fin 3, ℕ) :=
      let k := c.blocks.length
      ⟨fun j =>
        if j.val < k then
          ⟨(bval c j.val + 1 - 2 * bval c (j.val + 1)) % 3, Nat.mod_lt _ (by omega)⟩
        else
          ⟨((bval c k - 1) / 2 ^ (j.val - k)) % 2, by omega⟩,
       k⟩
    -- Helper properties of c in partitions
    have hc_props : ∀ c ∈ partitions,
        let k := c.blocks.length
        0 < k ∧ k ≤ n ∧
        (∀ i ≤ k, 1 ≤ bval c i) ∧
        (∀ j < k, bval c (j + 1) = bval c j / 2 ∨ bval c (j + 1) = (bval c j + 1) / 2) ∧
        (Finset.range k).sum (fun j => bval c (j + 1)) = n := by
      intro c hc
      simp only [partitions, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hsum := c.blocks_sum
      have hk_pos : 0 < c.blocks.length := by
        cases h : c.blocks with
        | nil => rw [h] at hsum; simp at hsum; omega
        | cons _ _ => simp
      have hpos_all : ∀ i ≤ c.blocks.length, 1 ≤ bval c i := by
        intro i hi
        cases i with
        | zero => simp [bval]; omega
        | succ m =>
          simp only [bval, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hm : m < c.blocks.length := by omega
          rw [list_getD_eq_getElem hm]
          exact c.blocks_pos (List.getElem_mem hm)
      have hsum_range : (Finset.range c.blocks.length).sum (fun j => bval c (j + 1)) = n := by
        have h1 : (Finset.range c.blocks.length).sum (fun j => bval c (j + 1)) =
            (Finset.range c.blocks.length).sum (fun j => c.blocks.getD j 0) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [bval]
        rw [h1, ← list_sum_eq_range_sum, hsum]
      have hk_le : c.blocks.length ≤ n := by
        have h1 : (Finset.range c.blocks.length).sum (fun _ => 1) ≤
            (Finset.range c.blocks.length).sum (fun j => bval c (j + 1)) :=
          Finset.sum_le_sum (fun j hj => hpos_all (j + 1) (by rw [Finset.mem_range] at hj; omega))
        simp at h1
        omega
      have hstep : ∀ j < c.blocks.length,
          bval c (j + 1) = bval c j / 2 ∨ bval c (j + 1) = (bval c j + 1) / 2 := by
        have hall := (zip_cons_all_iff n c.blocks _).mp hc
        intro j hj
        have h := hall j hj
        simp only [decide_eq_true_eq] at h
        simpa [bval] using h
      exact ⟨hk_pos, hk_le, hpos_all, hstep, hsum_range⟩
    -- Use Finset.sum_bij
    refine Finset.sum_bij (fun c _ => phi c) ?_ ?_ ?_ ?_
    · -- Maps into expansions.sigma cuts
      intro c hc
      rcases hc_props c hc with ⟨hk_pos, hk_le, hpos_all, hstep, hsum_range⟩
      set k := c.blocks.length
      set e := (phi c).1
      have he_below : ∀ j : Fin n, j.val < k → (e j).val = bval c j.val + 1 - 2 * bval c (j.val + 1) := by
        intro j hj
        have hj' : j.val < c.blocks.length := hj
        dsimp only [e, phi]
        rw [ite_eq_left_iff.mpr (fun h => absurd hj' h)]
        have hs := hstep j.val hj
        have hlt3 : bval c j.val + 1 - 2 * bval c (j.val + 1) < 3 := by omega
        exact Nat.mod_eq_of_lt hlt3
      have he_above : ∀ j : Fin n, k ≤ j.val → (e j).val = ((bval c k - 1) / 2 ^ (j.val - k)) % 2 := by
        intro j hj
        have hnot : ¬ j.val < c.blocks.length := not_lt.mpr hj
        dsimp only [e, phi]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      have hbk_bound : bval c k - 1 < 2 ^ (n - k) := by
        have hsplit : (Finset.range k).sum (fun j => bval c (j + 1)) =
            (Finset.range (k - 1)).sum (fun j => bval c (j + 1)) + bval c k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, Finset.sum_range_succ]
          rw [← hk1]
        have hge : k - 1 ≤ (Finset.range (k - 1)).sum (fun j => bval c (j + 1)) := by
          calc k - 1 = (Finset.range (k - 1)).sum (fun _ => 1) := by simp
            _ ≤ (Finset.range (k - 1)).sum (fun j => bval c (j + 1)) :=
                Finset.sum_le_sum (fun j hj => hpos_all (j + 1) (by rw [Finset.mem_range] at hj; omega))
        have hbk_le : bval c k - 1 ≤ n - k := by omega
        exact Nat.lt_of_le_of_lt hbk_le (Nat.lt_two_pow_self)
      have habove_sum : (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k)) = bval c k - 1 := by
        have h1 : (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k)) =
            (atOrAbove k).sum (fun j => (((bval c k - 1) / 2 ^ (j.val - k)) % 2) * 2 ^ (j.val - k)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [atOrAbove, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [he_above j hj]
        rw [h1]
        dsimp only [atOrAbove, positions]
        rw [sum_fin_atOrAbove_eq_range hk_le (fun t => ((bval c k - 1) / 2 ^ t) % 2 * 2 ^ t)]
        exact sum_binary_digits (n - k) (bval c k - 1) hbk_bound
      have he_exp : e ∈ expansions := by
        simp only [expansions, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [sum_fin_univ_split hk_le]
        have hpart1 : (below k).sum (fun j => (e j).val * 2 ^ j.val) =
            (Finset.range k).sum (fun j => (bval c j + 1 - 2 * bval c (j + 1)) * 2 ^ j) := by
          have h1 : (below k).sum (fun j => (e j).val * 2 ^ j.val) =
              (below k).sum (fun j => (bval c j.val + 1 - 2 * bval c (j.val + 1)) * 2 ^ j.val) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp only [below, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [he_below j hj]
          rw [h1]
          dsimp only [below, positions]
          exact sum_fin_below_eq_range hk_le (fun j => (bval c j + 1 - 2 * bval c (j + 1)) * 2 ^ j)
        have hpart2 : (atOrAbove k).sum (fun j => (e j).val * 2 ^ j.val) =
            (bval c k - 1) * 2 ^ k := by
          have h1 : (atOrAbove k).sum (fun j => (e j).val * 2 ^ j.val) =
              ((atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k))) * 2 ^ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp only [atOrAbove, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
          rw [h1, habove_sum]
        rw [hpart1, hpart2]
        have htel := telescope_pow (bval c) k hstep hpos_all
        simpa [bval] using htel
      have hk_cut : k ∈ cuts e := by
        simp only [cuts, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, hk_pos, ?_, ?_⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          simp only [atOrAbove, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [he_above j hj]
          omega
        · have hpart1 : (below k).sum (fun j => (e j).val) =
              (Finset.range k).sum (fun j => bval c j + 1 - 2 * bval c (j + 1)) := by
            have h1 : (below k).sum (fun j => (e j).val) =
                (below k).sum (fun j => bval c j.val + 1 - 2 * bval c (j.val + 1)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp only [below, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [he_below j hj]
            rw [h1]
            dsimp only [below, positions]
            exact sum_fin_below_eq_range hk_le (fun j => bval c j + 1 - 2 * bval c (j + 1))
          rw [hpart1, habove_sum]
          have htel := telescope_lin (bval c) k hstep hpos_all
          have hpk := hpos_all k (le_refl k)
          have hb0 : bval c 0 = n := rfl
          have hsum_k : (Finset.range k).sum (fun j => bval c (j + 1)) = n := hsum_range
          omega
      exact Finset.mem_sigma.mpr ⟨he_exp, hk_cut⟩
    · -- Injectivity of phi
      intro c₁ hc₁ c₂ hc₂ hphi
      rcases hc_props c₁ hc₁ with ⟨hk1_pos, hk1_le, hpos1, hstep1, hsum1⟩
      rcases hc_props c₂ hc₂ with ⟨hk2_pos, hk2_le, hpos2, hstep2, hsum2⟩
      have hlen : c₁.blocks.length = c₂.blocks.length := congrArg Sigma.snd hphi
      have he_eq : (phi c₁).1 = (phi c₂).1 := congrArg Sigma.fst hphi
      set k := c₁.blocks.length
      -- First show bval c₁ k = bval c₂ k from binary digits above k
      have hbk_eq : bval c₁ k = bval c₂ k := by
        have hlt1 : bval c₁ k - 1 < 2 ^ (n - k) := by
          have hsplit : (Finset.range k).sum (fun j => bval c₁ (j + 1)) =
              (Finset.range (k - 1)).sum (fun j => bval c₁ (j + 1)) + bval c₁ k := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, Finset.sum_range_succ]
            rw [← hk1]
          have hge : k - 1 ≤ (Finset.range (k - 1)).sum (fun j => bval c₁ (j + 1)) := by
            calc k - 1 = (Finset.range (k - 1)).sum (fun _ => 1) := by simp
              _ ≤ (Finset.range (k - 1)).sum (fun j => bval c₁ (j + 1)) :=
                  Finset.sum_le_sum (fun j hj => hpos1 (j + 1) (by rw [Finset.mem_range] at hj; omega))
          exact Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
        have hlt2 : bval c₂ k - 1 < 2 ^ (n - k) := by
          have hsplit : (Finset.range k).sum (fun j => bval c₂ (j + 1)) =
              (Finset.range (k - 1)).sum (fun j => bval c₂ (j + 1)) + bval c₂ k := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, Finset.sum_range_succ]
            rw [← hk1]
          have hge : k - 1 ≤ (Finset.range (k - 1)).sum (fun j => bval c₂ (j + 1)) := by
            calc k - 1 = (Finset.range (k - 1)).sum (fun _ => 1) := by simp
              _ ≤ (Finset.range (k - 1)).sum (fun j => bval c₂ (j + 1)) :=
                  Finset.sum_le_sum (fun j hj => hpos2 (j + 1) (by rw [Finset.mem_range] at hj; omega))
          rw [← hlen] at hsum2
          exact Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
        have hsum_eq : bval c₁ k - 1 = bval c₂ k - 1 := by
          rw [← sum_binary_digits (n - k) (bval c₁ k - 1) hlt1,
              ← sum_binary_digits (n - k) (bval c₂ k - 1) hlt2]
          refine Finset.sum_congr rfl ?_
          intro t ht
          rw [Finset.mem_range] at ht
          have hjt := congrFun he_eq ⟨k + t, by omega⟩
          have hval := congrArg Fin.val hjt
          dsimp only [phi] at hval
          rw [ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega)] at hval
          dsimp only at hval
          have hlen1 : c₁.blocks.length = k := rfl
          have hlen2 : c₂.blocks.length = k := hlen.symm
          rw [hlen1, hlen2, Nat.add_sub_cancel_left] at hval
          rw [hval]
        have hp1 := hpos1 k (le_refl k)
        have hp2 := hpos2 k (by omega)
        omega
      -- Backwards induction for bval c₁ (k - t) = bval c₂ (k - t)
      have hb_eq : ∀ t ≤ k, bval c₁ (k - t) = bval c₂ (k - t) := by
        intro t
        induction t with
        | zero => intro _; simpa using hbk_eq
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hlt : k - (t + 1) < k := by omega
          have hjt := congrFun he_eq ⟨k - (t + 1), by omega⟩
          have hval := congrArg Fin.val hjt
          dsimp only [phi] at hval
          rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
              ite_eq_left_iff.mpr (fun h => by omega)] at hval
          dsimp only at hval
          have hs1 := hstep1 (k - (t + 1)) hlt
          have hs2 := hstep2 (k - (t + 1)) (by omega)
          have hm1 : bval c₁ (k - (t + 1)) + 1 - 2 * bval c₁ (k - (t + 1) + 1) < 3 := by omega
          have hm2 : bval c₂ (k - (t + 1)) + 1 - 2 * bval c₂ (k - (t + 1) + 1) < 3 := by omega
          rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
          have hidx : k - (t + 1) + 1 = k - t := by omega
          rw [hidx] at hval hs1 hs2
          have hle1 : 2 * bval c₁ (k - t) ≤ bval c₁ (k - (t + 1)) + 1 := by omega
          have hle2 : 2 * bval c₂ (k - t) ≤ bval c₂ (k - (t + 1)) + 1 := by omega
          omega
      ext1
      refine List.ext_getElem hlen ?_
      intro i hi1 hi2
      have hbi := hb_eq (k - (i + 1)) (by omega)
      have hidx : k - (k - (i + 1)) = i + 1 := by omega
      rw [hidx] at hbi
      simp only [bval, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hbi
      rw [← list_getD_eq_getElem hi1, ← list_getD_eq_getElem hi2]
      exact hbi
    · -- Surjectivity of phi
      intro p hp
      rcases p with ⟨e, k⟩
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨he_exp, hk_cut⟩
      simp only [expansions, Finset.mem_filter, Finset.mem_univ, true_and] at he_exp
      simp only [cuts, Finset.mem_filter, Finset.mem_range] at hk_cut
      rcases hk_cut with ⟨hk_lt, hk_pos, hno2, hcut_eq⟩
      have hk_le : k ≤ n := by omega
      have he_lt2 : ∀ j : Fin n, k ≤ j.val → (e j).val < 2 := by
        intro j hj
        have hlt3 := (e j).isLt
        have hne2 : (e j).val ≠ 2 := by
          intro heq
          have hmem : j ∈ (atOrAbove k).filter (fun j => (e j).val = 2) := by
            simp [atOrAbove, positions, hj, heq]
          have hpos : 0 < ((atOrAbove k).filter (fun j => (e j).val = 2)).card :=
            Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        omega
      let tailVal : ℕ := (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k))
      let bBack : ℕ → ℕ := Nat.rec (1 + tailVal) (fun t prev =>
        if h : k - 1 - t < n then 2 * prev + (e ⟨k - 1 - t, h⟩).val - 1 else prev)
      have hbBack_pos : ∀ t ≤ k, 1 ≤ bBack t := by
        intro t
        induction t with
        | zero => intro _; change 1 ≤ 1 + tailVal; omega
        | succ t ih =>
          intro ht
          have hp := ih (by omega)
          have hlt : k - 1 - t < n := by omega
          change 1 ≤ (if h : k - 1 - t < n then 2 * bBack t + (e ⟨k - 1 - t, h⟩).val - 1 else bBack t)
          rw [dif_pos hlt]
          omega
      let bSeq (i : ℕ) : ℕ := bBack (k - i)
      have hbSeq_pos : ∀ i ≤ k, 1 ≤ bSeq i := fun i hi => hbBack_pos (k - i) (by omega)
      have hbSeq_k : bSeq k = 1 + tailVal := by simp [bSeq, bBack]
      have hbSeq_rec : ∀ j (hj : j < k),
          bSeq j = 2 * bSeq (j + 1) + (e ⟨j, Nat.lt_of_lt_of_le hj hk_le⟩).val - 1 := by
        intro j hj
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        have hidx : k - 1 - (k - (j + 1)) = j := by omega
        simp only [bSeq, hsub, bBack, hidx, Nat.lt_of_lt_of_le hj hk_le, ↓reduceDIte]
      have hbSeq_step : ∀ j < k, bSeq (j + 1) = bSeq j / 2 ∨ bSeq (j + 1) = (bSeq j + 1) / 2 := by
        intro j hj
        have hrec := hbSeq_rec j hj
        have hlt3 := (e ⟨j, Nat.lt_of_lt_of_le hj hk_le⟩).isLt
        have hp1 := hbSeq_pos (j + 1) (by omega)
        omega
      have hbSeq_diff : ∀ j (hj : j < k),
          bSeq j + 1 - 2 * bSeq (j + 1) = (e ⟨j, Nat.lt_of_lt_of_le hj hk_le⟩).val := by
        intro j hj
        have hrec := hbSeq_rec j hj
        have hp1 := hbSeq_pos (j + 1) (by omega)
        omega
      have hbSeq_zero : bSeq 0 = n := by
        have htel := telescope_pow bSeq k hbSeq_step hbSeq_pos
        have h1 : (Finset.range k).sum (fun j => (bSeq j + 1 - 2 * bSeq (j + 1)) * 2 ^ j) =
            (below k).sum (fun j => (e j).val * 2 ^ j.val) := by
          rw [← sum_fin_below_eq_range hk_le (fun j => (bSeq j + 1 - 2 * bSeq (j + 1)) * 2 ^ j)]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [below, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hbSeq_diff j.val hj]
        have h2 : (bSeq k - 1) * 2 ^ k = (atOrAbove k).sum (fun j => (e j).val * 2 ^ j.val) := by
          rw [hbSeq_k, Nat.add_sub_cancel_left]
          simp only [tailVal, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [atOrAbove, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
        rw [h1, h2, ← sum_fin_univ_split hk_le, he_exp] at htel
        have hp0 := hbSeq_pos 0 (Nat.zero_le k)
        omega
      have hbSeq_sum : (Finset.range k).sum (fun j => bSeq (j + 1)) = n := by
        have htel := telescope_lin bSeq k hbSeq_step hbSeq_pos
        have h1 : (Finset.range k).sum (fun j => bSeq j + 1 - 2 * bSeq (j + 1)) =
            (below k).sum (fun j => (e j).val) := by
          rw [← sum_fin_below_eq_range hk_le (fun j => bSeq j + 1 - 2 * bSeq (j + 1))]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [below, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hbSeq_diff j.val hj]
        rw [h1, hbSeq_k, hbSeq_zero] at htel
        omega
      let blocks : List ℕ := List.ofFn (fun i : Fin k => bSeq (i.val + 1))
      have hblocks_len : blocks.length = k := by simp [blocks]
      have hblocks_getD : ∀ j < k, blocks.getD j 0 = bSeq (j + 1) := by
        intro j hj
        rw [list_getD_eq_getElem (by rw [hblocks_len]; exact hj)]
        simp [blocks]
      have hblocks_sum : blocks.sum = n := by
        rw [list_sum_eq_range_sum, hblocks_len]
        have h1 : (Finset.range k).sum (fun i => blocks.getD i 0) =
            (Finset.range k).sum (fun i => bSeq (i + 1)) :=
          Finset.sum_congr rfl (fun i hi => hblocks_getD i (Finset.mem_range.mp hi))
        rw [h1, hbSeq_sum]
      have hblocks_pos : ∀ x ∈ blocks, 0 < x := by
        intro x hx
        simp only [blocks, List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩
        have := hbSeq_pos (i.val + 1) (by omega)
        omega
      let c : Composition n := ⟨blocks, fun hx => hblocks_pos _ hx, hblocks_sum⟩
      have hbval_eq : ∀ i ≤ k, bval c i = bSeq i := by
        intro i hi
        cases i with
        | zero => simp [bval, hbSeq_zero]
        | succ m =>
          simp only [bval, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c]
          exact hblocks_getD m (by omega)
      have hc_mem : c ∈ partitions := by
        simp only [partitions, Finset.mem_filter, Finset.mem_univ, true_and, steps, c]
        rw [zip_cons_all_iff]
        intro i hi
        rw [hblocks_len] at hi
        simp only [decide_eq_true_eq]
        have h1 : (if i = 0 then n else blocks.getD (i - 1) 0) = bSeq i := by
          cases i with
          | zero => simp [hbSeq_zero]
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact hblocks_getD m (by omega)
        rw [h1, hblocks_getD i hi]
        exact hbSeq_step i hi
      refine ⟨c, hc_mem, ?_⟩
      refine Sigma.ext ?_ (heq_of_eq (by change blocks.length = k; exact hblocks_len))
      funext j
      ext
      by_cases hj : j.val < k
      · have hj' : j.val < c.blocks.length := by change j.val < blocks.length; omega
        dsimp only [phi]
        rw [ite_eq_left_iff.mpr (fun h => absurd hj' h)]
        dsimp only
        rw [hbval_eq j.val (by omega), hbval_eq (j.val + 1) (by omega), hbSeq_diff j.val hj]
        exact Nat.mod_eq_of_lt (e j).isLt
      · have hnot : ¬ j.val < c.blocks.length := by change ¬ j.val < blocks.length; omega
        dsimp only [phi]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
        dsimp only
        rw [show c.blocks.length = k from hblocks_len]
        rw [hbval_eq k (le_refl k), hbSeq_k, Nat.add_sub_cancel_left]
        have htail : tailVal = (Finset.range (n - k)).sum (fun t =>
            (if h : k + t < n then (e ⟨k + t, h⟩).val else 0) * 2 ^ t) := by
          simp only [tailVal]
          have h1 : (atOrAbove k).sum (fun j => (e j).val * 2 ^ (j.val - k)) =
              (atOrAbove k).sum (fun j =>
                (if h : k + (j.val - k) < n then (e ⟨k + (j.val - k), h⟩).val else 0) * 2 ^ (j.val - k)) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            simp only [atOrAbove, positions, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hadd : k + (x.val - k) = x.val := Nat.add_sub_of_le hx
            have hlt : k + (x.val - k) < n := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1
            exact congrArg (fun z => (e z).val) (Fin.ext hadd.symm)
          rw [h1]
          dsimp only [atOrAbove, positions]
          exact sum_fin_atOrAbove_eq_range hk_le (fun t => (if h : k + t < n then (e ⟨k + t, h⟩).val else 0) * 2 ^ t)
        rw [htail]
        have htlt : j.val - k < n - k := by omega
        have hdig := binary_digit_eq_of_sum
          (fun t => if h : k + t < n then (e ⟨k + t, h⟩).val else 0)
          (fun t ht => by
            have hlt : k + t < n := by omega
            simp only [hlt, ↓reduceDIte]
            exact he_lt2 ⟨k + t, hlt⟩ (by simp))
          (j.val - k) htlt
        rw [hdig]
        have hadd : k + (j.val - k) = j.val := by omega
        have hlt : k + (j.val - k) < n := by omega
        simp only [hlt, ↓reduceDIte]
        exact congrArg (fun z => (e z).val) (Fin.ext hadd)
    · -- Weight equality
      intro c hc
      rcases hc_props c hc with ⟨hk_pos, hk_le, hpos_all, hstep, hsum_range⟩
      congr 1
      rw [zip_cons_countP_eq]
      simp only [ones, below, positions, phi]
      refine Finset.card_bij (fun i hi => ⟨i, by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi.1, ↓reduceIte]
        have hs := hstep i hi.1
        have hlt3 : bval c i + 1 - 2 * bval c (i + 1) < 3 := by omega
        rw [Nat.mod_eq_of_lt hlt3]
        have hbi : (if i = 0 then n else c.blocks.getD (i - 1) 0) = bval c i := rfl
        have hbi1 : c.blocks.getD i 0 = bval c (i + 1) := by simp [bval]
        rw [hbi, hbi1] at hi
        omega
      · intro i₁ _ i₂ _ h
        exact congrArg Fin.val h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨hjlt, hjval⟩
        simp only [hjlt, ↓reduceIte] at hjval
        have hs := hstep j.val hjlt
        have hlt3 : bval c j.val + 1 - 2 * bval c (j.val + 1) < 3 := by omega
        rw [Nat.mod_eq_of_lt hlt3] at hjval
        refine ⟨j.val, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
        refine ⟨hjlt, ?_⟩
        have hbi : (if j.val = 0 then n else c.blocks.getD (j.val - 1) 0) = bval c j.val := rfl
        have hbi1 : c.blocks.getD j.val 0 = bval c (j.val + 1) := by simp [bval]
        rw [hbi, hbi1]
        omega
