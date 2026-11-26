import Mathlib.Tactic
import Analysis.Section_8_1
import Analysis.Section_8_2

/-!
# Analysis I, Section 8.3: Uncountable sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Uncountable sets.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

-/

namespace Chapter8

/-- Theorem 8.3.1 -/
theorem EqualCard.power_set_false (X:Type) : ¬ EqualCard X (Set X) := by -- This proof is written to follow the structure of the original text.
  by_contra!; choose f hf using this
  set A := {x | x ∉ f x }; choose x hx using hf.2 A
  by_cases h : x ∈ A <;> have h' := h
  . simp [A] at h'; simp_all
  rw [←hx] at h'
  have : x ∈ A := by simp [A, h']
  contradiction

theorem Uncountable.iff (X:Type) : Uncountable X ↔ ¬ AtMostCountable X := by
  rw [AtMostCountable.iff, uncountable_iff_not_countable]


theorem Uncountable.equiv {X Y: Type} (hXY : EqualCard X Y) :
  Uncountable X ↔ Uncountable Y := by
    simp [Uncountable.iff, AtMostCountable.equiv hXY]

/-- Corollary 8.3.3 -/
theorem Uncountable.power_set_nat : Uncountable (Set ℕ) := by
  -- This proof is written to follow the structure of the original text.
  rw [Uncountable.iff]
  unfold AtMostCountable
  have : ¬ CountablyInfinite (Set ℕ) := by
    have := EqualCard.power_set_false ℕ
    contrapose! this; exact this.symm
  have : ¬ Finite (Set ℕ) := by
    by_contra!
    have : Finite ((fun x:ℕ ↦ ({x}:Set ℕ)) '' .univ) := Finite.Set.subset (s := .univ) (by aesop)
    replace : Finite ℕ := by
      apply Finite.of_finite_univ
      rw [←Set.finite_coe_iff]
      apply Finite.Set.finite_of_finite_image (f := fun x ↦ ({x}:Set ℕ))
      intro _ _ _ _ _; aesop
    have hinf : ¬ Finite ℕ := by rw [not_finite_iff_infinite]; infer_instance
    contradiction
  tauto

open Real in
/-- Corollary 8.3.4 -/
theorem Uncountable.real : Uncountable ℝ := by
  -- This proof is written to follow the structure of the original text.
  set a : ℕ → ℝ := fun n ↦ (10:ℝ)^(-(n:ℝ))
  set f : Set ℕ → ℝ := fun A ↦ ∑' n:A, a n
  have hsummable (A: Set ℕ) : Summable (fun n:A ↦ a n) := by
    apply Summable.subtype (f := a)
    convert summable_geometric_of_lt_one (?_:0 ≤ (1/10:ℝ)) ?_ using 2 with n <;> try norm_num
    unfold a
    rw [one_div_pow, rpow_neg, one_div]; simp; norm_num
  have h_decomp {A B C: Set ℕ} (hC : C = A ∪ B) (hAB: ∀ n, n ∉ A ∩ B) :  ∑' n:C, a n = ∑' n:A, a n + ∑' n:B, a n := by
    convert Summable.tsum_union_disjoint ?_ ?_ ?_ <;> first | infer_instance | try apply hsummable
    . rw [hC]
    rw [Set.disjoint_iff_inter_eq_empty]; grind
  have h_nonneg (A:Set ℕ) : ∑' n:A, a n ≥ 0 := by simp [a]; positivity
  have h_congr {A B: Set ℕ} (hAB: A = B) : ∑' n:A, a n = ∑' n:B, a n  := by rw [hAB]
  have : Function.Injective f := by
    intro A B hAB; by_contra!
    rw [←Set.symmDiff_nonempty] at this
    apply Nat.min_spec at this
    set n₀ := Nat.min (symmDiff A B)
    simp [symmDiff] at this; choose h1 h2 using this
    wlog h : n₀ ∈ A ∧ n₀ ∉ B generalizing A B
    . simp [h] at h1
      apply this hAB.symm <;> simp [symmDiff_comm] <;> grind
    replace h2 {n:ℕ} (hn: n < n₀) : n ∈ A ↔ n ∈ B := by grind
    have : (0:ℝ) > 0 := calc
      _ = f A - f B := by linarith
      _ = ∑' n:A, a n - ∑' n:B, a n := rfl
      _ = (∑' n:{n ∈ A|n ≤ n₀}, a n + ∑' n:{n ∈ A|n > n₀}, a n) -
          (∑' n:{n ∈ B|n ≤ n₀}, a n + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp; grind
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + ∑' n:{n ∈ A|n = n₀}, a n) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + ∑' n:{n ∈ B|n = n₀}, a n) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp [le_iff_lt_or_eq]
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + a n₀) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + 0) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr 3
        . calc
            _ = ∑' n:({n₀}:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
        . calc
            _ = ∑' n:(∅:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
      _ = (∑' n:{n ∈ A|n < n₀}, a n - ∑' n:{n ∈ B|n < n₀}, a n) + a n₀ +
          ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by abel
      _ = 0 + a n₀ + ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by
        congr; rw [sub_eq_zero]; apply tsum_congr_set_coe; grind
      _ ≥ 0 + a n₀ + 0 - ∑' n:{n|n > n₀}, a n := by
        gcongr; positivity
        calc
          _ = ∑' (n : {n ∈ B|n > n₀}), a n + ∑' (n : {n ∉ B|n > n₀}), a n := by
            apply h_decomp
            . ext n; simp; tauto
            intro n hn; simp at hn; tauto
          _ ≥ ∑' (n : {n ∈ B|n > n₀}), a n + 0 := by gcongr; solve_by_elim
          _ = _ := by simp
      _ = 0 + (10:ℝ)^(-(n₀:ℝ)) + 0 - (1 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by
        congr
        set ι : ℕ → {n | n > n₀} := fun j ↦ ⟨ j+(n₀+1), by simp; linarith ⟩
        have hι : Function.Bijective ι := by
          split_ands
          . intro j k hjk; simpa [ι] using hjk
          intro ⟨ n, hn ⟩; simp [ι] at hn ⊢; use n - n₀ - 1; omega
        rw [←(Equiv.ofBijective ι hι).tsum_eq]
        simp [ι, a]
        calc
          _ = ∑' j:ℕ, (10:ℝ)^(-1-n₀:ℝ) * (1/(10:ℝ))^j := by
            apply tsum_congr; intro j
            simp only [Equiv.ofBijective, DFunLike.coe, EquivLike.coe]
            rw [pow_add, pow_add, rpow_sub, rpow_neg, rpow_one, rpow_natCast] <;> try positivity
            simp; congr
          _ = (10:ℝ)^(-1-n₀:ℝ) * ∑' j:ℕ, (1/(10:ℝ))^j := tsum_mul_left
          _ = _ := by
            rw [tsum_geometric_of_lt_one, (?_:-1 - (n₀:ℝ) = (-n₀:ℝ) + (-1:ℝ)),
                rpow_add, rpow_neg, rpow_natCast] <;> try positivity
            ring; abel; norm_num
      _ = (8 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by ring
      _ > 0 := by positivity
    simp at this
  replace : EqualCard (Set ℕ) (Set.range f) := ⟨(Equiv.ofInjective _ this).toFun, (Equiv.ofInjective _ this).bijective⟩
  replace := (equiv this).mp power_set_nat
  contrapose this
  rw [not_uncountable_iff] at this ⊢
  apply SetCoe.countable

/-- Exercise 8.3.1 -/
example {X:Type} [Finite X] : Nat.card (Set X) = 2 ^ Nat.card X := by
  classical
  induction' hcard : Nat.card X with k hind generalizing X
  · haveI : IsEmpty X := by
      obtain h | h := Nat.card_eq_zero.mp hcard
      · exact h
      · exact h.false.elim
    simp [Nat.card_eq_fintype_card]
  · have : Nat.card X ≠ 0 := by omega
    obtain ⟨hnemp, _⟩ := Nat.card_ne_zero.mp this
    let x := hnemp.some
    let X' := {a : X // a ≠ x}
    have hX' : Nat.card X' = k := by
      letI := Fintype.ofFinite X
      have : Nat.card X' = Nat.card X - 1 := by
        simp [X', Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      omega
    have hpX' := hind hX'
    let e : Set X ≃ Prop × Set X' := {
      toFun := fun s ↦ (x ∈ s, {a | a.val ∈ s})
      invFun := fun p ↦ {a | ∃ h : a ≠ x, (⟨a, h⟩ : X') ∈ p.2} ∪ {a | a = x ∧ p.1}
      left_inv := by
        intro s
        ext a
        by_cases h : a = x <;> simp [Set.mem_setOf_eq, h]
        rfl
      right_inv := by
        intro ⟨p, s⟩
        apply Prod.ext
        · simp
        · ext a
          simp [a.property]
    }
    calc
      Nat.card (Set X) = Nat.card (Prop × Set X') := Nat.card_congr e
      _ = 2 * Nat.card (Set X') := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
      _ = 2 ^ (k + 1) := by rw [hpX', pow_succ]; omega

open Classical in
/-- Exercise 8.3.2.  Some subtle type changes due to how sets are implemented in Mathlib. Also we shift the sequence {lit}`D` by one so that we can work in {lean}`Set A` rather than {lean}`Set B`. -/
theorem Schroder_Bernstein_lemma {X: Type} {A B C: Set X} (hAB: A ⊆ B) (hBC: B ⊆ C) (f: C ↪ A) :
  let D : ℕ → Set A := Nat.rec ((f.image ∘ ((B.embeddingOfSubset _ hBC).image)) {x:B | ↑x ∉ A}) (fun _ ↦ (f.image ∘ ((B.embeddingOfSubset _ hBC).image) ∘ (A.embeddingOfSubset _ hAB).image))
  Set.univ.PairwiseDisjoint D ∧
  let g : A → B := fun x ↦ if h: x ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = x then h.2.choose else ⟨ ↑x, hAB x.property ⟩
  Function.Bijective g
  := by
    let eAB := A.embeddingOfSubset B hAB
    let eBC := B.embeddingOfSubset C hBC
    let F (y : B) : A := f (eBC y)
    set D : ℕ → Set A := Nat.rec
      ((f.image ∘ eBC.image) {y : B | ↑y ∉ A})
      (fun _ ↦ f.image ∘ eBC.image ∘ eAB.image)

    have hD0 {x : A} : x ∈ D 0 ↔ ∃ y : B, ↑y ∉ A ∧ F y = x := by
      change x ∈ f '' (eBC '' {y : B | ↑y ∉ A}) ↔ _
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hfy⟩
        exact ⟨y, hy, hfy⟩
      · rintro ⟨y, hy, hfy⟩
        exact ⟨eBC y, ⟨y, hy, rfl⟩, hfy⟩
    have hDsucc {n : ℕ} {x : A} :
        x ∈ D (n + 1) ↔ ∃ a ∈ D n, F (eAB a) = x := by
      change x ∈ f '' (eBC '' (eAB '' D n)) ↔ _
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hfa⟩
        exact ⟨a, ha, hfa⟩
      · rintro ⟨a, ha, hfa⟩
        exact ⟨eBC (eAB a), ⟨eAB a, ⟨a, ha, rfl⟩, rfl⟩, hfa⟩
    have hF : Function.Injective F := f.injective.comp eBC.injective
    have hF_not_D0 (a : A) : F (eAB a) ∉ D 0 := by
      intro ha
      obtain ⟨y, hy, heq⟩ := hD0.mp ha
      rw [hF heq] at hy
      exact hy a.property

    have hD_disjoint_ind {i j : ℕ} (hdisj : Disjoint (D i) (D j)) :
        Disjoint (D (i + 1)) (D (j + 1)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxi hxj
      obtain ⟨a, ha, hfa⟩ := hDsucc.mp hxi
      obtain ⟨b, hb, hfb⟩ := hDsucc.mp hxj
      have hab : a = b := eAB.injective (hF (hfa.trans hfb.symm))
      exact hdisj ha (hab.symm ▸ hb)
    have hdisj_of_lt (i j : ℕ) (hij : i < j) : Disjoint (D i) (D j) := by
      induction i generalizing j with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Set.disjoint_left]
          intro x hx0 hxj
          obtain ⟨a, _, rfl⟩ := hDsucc.mp hxj
          exact hF_not_D0 a hx0
      | succ i ih =>
        cases j with
        | zero => omega
        | succ j =>
          exact hD_disjoint_ind (ih j (Nat.lt_of_succ_lt_succ hij))
    have h_pairwise_disjoint : Set.univ.PairwiseDisjoint D := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj_of_lt i j h
      · exact (hdisj_of_lt j i h).symm

    set U : Set A := ⋃ n, D n
    have hpreimage {x : A} (hx : x ∈ U) : ∃ y : B, F y = x := by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      cases n with
      | zero =>
        obtain ⟨y, _, hfy⟩ := hD0.mp hn
        exact ⟨y, hfy⟩
      | succ n =>
        obtain ⟨a, _, hfa⟩ := hDsucc.mp hn
        exact ⟨eAB a, hfa⟩
    -- For points of A, taking the image under F advances one stage in D.
    have hF_mem_U (a : A) : F (eAB a) ∈ U ↔ a ∈ U := by
      constructor
      · intro ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        cases n with
        | zero => exact (hF_not_D0 a hn).elim
        | succ n =>
          obtain ⟨b, hb, heq⟩ := hDsucc.mp hn
          have hba : b = a := eAB.injective (hF heq)
          exact Set.mem_iUnion.mpr ⟨n, hba ▸ hb⟩
      · intro ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨n + 1, hDsucc.mpr ⟨a, hn, rfl⟩⟩

    let g (x : A) : B := if h : x ∈ U ∧ ∃ y : B, F y = x then h.2.choose else eAB x
    change Set.univ.PairwiseDisjoint D ∧ Function.Bijective g
    have hfg {x : A} (hx : x ∈ U) : F (g x) = x := by
      have h : x ∈ U ∧ ∃ y : B, F y = x := ⟨hx, hpreimage hx⟩
      simp only [g, dif_pos h]
      exact h.2.choose_spec
    have hg {x : A} (hx : x ∉ U) : g x = eAB x := by
      exact dif_neg (fun h => hx h.1)
    have h_cross {a b : A} (ha : a ∈ U) (hb : b ∉ U) (heq : g a = g b) : False := by
      have hfa := hfg ha
      rw [heq, hg hb] at hfa
      exact hb ((hF_mem_U b).mp (hfa.symm ▸ ha))

    refine ⟨h_pairwise_disjoint, ?_, ?_⟩
    · intro a b heq
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · exact (hfg ha).symm.trans ((congrArg F heq).trans (hfg hb))
      · exact (h_cross ha hb heq).elim
      · exact (h_cross hb ha heq.symm).elim
      · exact eAB.injective ((hg ha).symm.trans (heq.trans (hg hb)))
    · intro y
      have h_inverse {y : B} (hy : F y ∈ U) : g (F y) = y := hF (hfg hy)
      by_cases hy : (y : X) ∈ A
      · let a : A := ⟨y, hy⟩
        have ha : eAB a = y := Subtype.ext rfl
        by_cases haU : a ∈ U
        · refine ⟨F y, h_inverse ?_⟩
          rw [← ha]
          exact (hF_mem_U a).mpr haU
        · exact ⟨a, (hg haU).trans ha⟩
      · exact ⟨F y, h_inverse (Set.mem_iUnion.mpr ⟨0, hD0.mpr ⟨y, hy, rfl⟩⟩)⟩

abbrev LeCard (X Y: Type) : Prop := ∃ f: X → Y, Function.Injective f

/-- Exercise 8.3.3 -/
theorem Schroder_Bernstein {X Y:Type} (hXY : LeCard X Y) (hYX : LeCard Y X) : EqualCard X Y := by
  obtain ⟨f, hf⟩ := hXY
  obtain ⟨g, hg⟩ := hYX
  let C : Set X := .univ
  let B := Set.range g
  let A := Set.range (g ∘ f)
  have hAB : A ⊆ B := Set.range_comp_subset_range f g
  have hBC : B ⊆ C := Set.subset_univ B

  let eXA : X ≃ A := Equiv.ofInjective (g ∘ f) (hg.comp hf)
  let f' : C ↪ A := (Equiv.Set.univ X).toEmbedding.trans eXA.toEmbedding
  obtain ⟨_, hbij⟩ := Schroder_Bernstein_lemma hAB hBC f'
  have heAB : EqualCard A B := ⟨_, hbij⟩
  have heBY : EqualCard B Y := EqualCard.iff.mpr ⟨(Equiv.ofInjective g hg).symm⟩
  have heXA : EqualCard X A := EqualCard.iff.mpr ⟨eXA⟩
  exact (heXA.trans heAB).trans heBY

abbrev LtCard (X Y: Type) : Prop := LeCard X Y ∧ ¬ EqualCard X Y

/-- Exercise 8.3.4 -/
example {X:Type} : LtCard X (Set X) := by
  refine ⟨?_, EqualCard.power_set_false _⟩ 
  . use fun x ↦ {x}
    exact Set.singleton_injective



example {A B C: Type} (hAB: LtCard A B) (hBC: LtCard B C) :
  LtCard A C := by
    obtain ⟨⟨f,hf⟩,hnAB ⟩ := hAB
    obtain ⟨⟨g,hg⟩,hnBC ⟩ := hBC
    refine ⟨⟨g∘f, hg.comp hf⟩ ,?_⟩ 
    contrapose hnAB with hAC
    choose fAC hfAC using hAC
    have e  := (Equiv.ofBijective fAC hfAC).symm
    have he :=  e.injective
    apply Schroder_Bernstein
    . use f
    use e∘g
    apply he.comp hg

abbrev CardOrder : Preorder Type := {
  le := LeCard
  lt := LtCard
  le_refl X := by
    use fun x ↦ x
    exact Function.injective_id
  le_trans X Y Z:= by
    rintro ⟨f,hf⟩ ⟨g,hg⟩  
    use g∘f
    apply hg.comp hf
  lt_iff_le_not_ge X Y:= by
    constructor
    . rintro ⟨hle,hne⟩ 
      simp only [hle, true_and]
      contrapose hne
      exact Schroder_Bernstein hle hne
    . rintro ⟨hle,hne⟩ 
      unfold LtCard
      simp only [hle,true_and]
      contrapose hne
      choose f hf using hne
      replace f := Equiv.ofBijective f hf
      use f.symm
      exact Equiv.injective f.symm
}

/-- Exercise 8.3.5 -/
example (X:Type) : ¬ CountablyInfinite (Set X) := by
  intro hP
  by_cases hFinite : Finite X
  · letI : Finite X := hFinite
    have hFiniteP : Finite (Set X) := inferInstance
    exact (not_finite_iff_infinite.mpr hP.toInfinite) hFiniteP
  · by_cases hCountable : Countable X
    · have hX : CountablyInfinite X :=
        (CountablyInfinite.iff' X).mpr ⟨hCountable, not_finite_iff_infinite.mp hFinite⟩
      obtain ⟨e⟩ := EqualCard.iff.mp hX
      letI : Uncountable (Set ℕ) := Uncountable.power_set_nat
      have hUncountableP : Uncountable (Set X) :=
        e.symm.injective.image_injective.uncountable
      exact hUncountableP.not_countable hP.toCountable
    · letI : Uncountable X := (uncountable_iff_not_countable X).mpr hCountable
      have hUncountableP : Uncountable (Set X) := Set.singleton_injective.uncountable
      exact hUncountableP.not_countable hP.toCountable

end Chapter8
