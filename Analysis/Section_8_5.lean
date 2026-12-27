import Mathlib.Tactic
import Analysis.Section_8_4

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 8.5: Ordered sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of {name}`PartialOrder`, {name}`LinearOrder`, and {name}`WellFoundedLT`, with some API.
- Strong induction.
- Zorn's lemma.

-/

namespace Chapter8

/-- Definition 8.5.1 - Here we just review the Mathlib {name}`PartialOrder` class. -/

example {X:Type} [PartialOrder X] (x:X) : x ≤ x := le_refl x
example {X:Type} [PartialOrder X] {x y:X} (h₁: x ≤ y) (h₂: y ≤ x) : x = y := antisymm h₁ h₂
example {X:Type} [PartialOrder X] {x y z:X} (h₁: x ≤ y) (h₂: y ≤ z) : x ≤ z := le_trans h₁ h₂
example {X:Type} [PartialOrder X] (x y:X) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne

@[implicit_reducible] def PartialOrder.mk {X:Type} [LE X]
  (hrefl: ∀ x:X, x ≤ x)
  (hantisymm: ∀ x y:X, x ≤ y → y ≤ x → x = y)
  (htrans: ∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) : PartialOrder X :=
{
  le := (· ≤ ·)
  le_refl := hrefl
  le_antisymm := hantisymm
  le_trans := htrans
}

example {X:Type} : PartialOrder (Set X) := by infer_instance
example {X:Type} (A B: Set X) : A ≤ B ↔ A ⊆ B := by rfl

/-- Definition 8.5.3.  Here we just review the Mathlib {name}`LinearOrder` class. -/
example {X:Type} [LinearOrder X] : PartialOrder X := by infer_instance
def IsTotal (X:Type) [PartialOrder X] : Prop := ∀ x y:X, x ≤ y ∨ y ≤ x
example {X:Type} [LinearOrder X] : IsTotal X := le_total

open Classical in
@[implicit_reducible] noncomputable def LinearOrder.mk {X:Type} [PartialOrder X]
  (htotal: IsTotal X) : LinearOrder X :=
{
   le_total := htotal
   toDecidableLE := decRel LE.le
}

/- Examples 8.5.4 -/
#check (inferInstance : LinearOrder ℕ)
#check (inferInstance : LinearOrder ℚ)
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : LinearOrder EReal)


@[implicit_reducible] noncomputable def LinearOrder.subtype {X:Type} [LinearOrder X] (A: Set X) : LinearOrder A :=
LinearOrder.mk (by
    intro ⟨x,hx⟩  ⟨y,hy⟩ 
    simp
    grind
  )

theorem IsTotal.subtype {X:Type} [PartialOrder X] {A: Set X} (hA: IsTotal X) : IsTotal A := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA x y; simp_all

theorem IsTotal.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) (hAB: B ⊆ A) : IsTotal B := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA ⟨ x, hAB hx ⟩ ⟨ y, hAB hy ⟩; simp_all

abbrev X_8_5_4 : Set (Set ℕ) := { {1,2}, {2}, {2,3}, {2,3,4}, {5} }
example : ¬ IsTotal X_8_5_4 := by
  intro h
  specialize h ⟨{5}, by simp⟩ ⟨{1,2}, by simp⟩ 
  simp at h

/-- Definition 8.5.5 (Maximal and minimal elements).  Here we use Mathlib's {name}`IsMax` and {name}`IsMin`. -/
theorem IsMax.iff {X:Type} [PartialOrder X] (x:X) :
  IsMax x ↔ ¬ ∃ y, x < y := by rw [isMax_iff_forall_not_lt]; grind

theorem IsMin.iff {X:Type} [PartialOrder X] (x:X) :
  IsMin x ↔ ¬ ∃ y, x > y := by rw [isMin_iff_forall_not_lt]; grind

/-- Examples 8.5.6 -/
example : IsMin (⟨ {2}, by aesop ⟩ : X_8_5_4) := by
  simp[IsMin.iff];grind
example : IsMax (⟨ {1,2}, by aesop ⟩ : X_8_5_4) := by
  simp[IsMax,Set.subset_def]
example : IsMax (⟨ {2,3,4}, by aesop ⟩ : X_8_5_4) := by
  simp[IsMax,Set.subset_def]
example : IsMin (⟨ {5}, by aesop ⟩ : X_8_5_4) ∧ IsMax (⟨ {5}, by aesop ⟩ : X_8_5_4) := by
  simp[IsMax,IsMin,Set.subset_def]
example : ¬ IsMin (⟨ {2,3}, by aesop ⟩ : X_8_5_4) ∧ ¬ IsMax (⟨ {2,3}, by aesop ⟩ : X_8_5_4) := by
  simp[IsMax,IsMin,Set.subset_def]


/-- Example 8.5.7 -/
example : IsMin (0:ℕ) := by simp
example (n:ℕ) : ¬ IsMax n := by simp
example (n:ℤ): ¬ IsMin n ∧ ¬ IsMax n := by simp

/-- Definition 8.5.8.  We use `[LinearOrder X] [WellFoundedLT X]` to describe well-ordered sets. -/
theorem WellFoundedLT.iff (X:Type) [LinearOrder X] :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := by
  unfold WellFoundedLT IsMin
  rw [WellFounded.wellFounded_iff_has_min]
  peel with A hA; constructor
  . intro ⟨ x, hxA, h ⟩; use ⟨ x, hxA ⟩; intro ⟨ y, hy ⟩ this; specialize h y hy
    simp at *; order
  intro ⟨ ⟨ x, hx ⟩, h ⟩; refine ⟨ _, hx, ?_ ⟩; intro y hy; specialize h (b := ⟨ _, hy ⟩)
  simp at h; contrapose! h; simp [h]; order

theorem WellFoundedLT.iff' {X:Type} [PartialOrder X] (h: IsTotal X) :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := @iff X (LinearOrder.mk h)

/-- Example 8.5.9 -/
example : WellFoundedLT ℕ := by
  rw [WellFoundedLT.iff]
  intro A hA; use ⟨ _, (Nat.min_spec hA).1 ⟩
  simp [IsMin]; grind [Nat.min_spec]

/-- Exercise 8.1.2 -/
example : ¬ WellFoundedLT ℤ := by 
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ
  simp at h
  choose a ha using h
  simp[IsMin] at ha
  specialize ha (a-1)
  simp at ha

example : ¬ WellFoundedLT ℚ := by 
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ
  simp at h
  choose a ha using h
  simp[IsMin] at ha
  specialize ha (a-1)
  simp at ha
  linarith
example : ¬ WellFoundedLT ℝ := by 
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ
  simp at h
  choose a ha using h
  simp[IsMin] at ha
  specialize ha (a-1)
  simp at ha
  linarith

/-- Exercise 8.5.8 (i) -/
theorem IsMax.ofFinite {X : Type} [LinearOrder X] [Finite X] [Nonempty X] :
    ∃ x : X, IsMax x := by
  haveI := Fintype.ofFinite X
  have h : ∀ s : Finset X, s.Nonempty → ∃ m ∈ s, ∀ y ∈ s, y ≤ m := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, hm, hmax⟩ := ih hs
        refine ⟨max a m, ?_, ?_⟩
        · rcases max_choice a m with h | h <;> simp [h, hm]
        · intro y hy
          simp only [Finset.mem_cons] at hy
          rcases hy with rfl | hy
          · exact le_max_left _ _
          · exact (hmax y hy).trans (le_max_right _ _)
  obtain ⟨m, _, hm⟩ := h Finset.univ Finset.univ_nonempty
  exact ⟨m, fun y _ => hm y (Finset.mem_univ y)⟩
/-- Exercise 8.5.8 (ii) -/
theorem IsMin.ofFinite {X:Type} [LinearOrder X] [Finite X] [Nonempty X] : ∃ x:X, IsMin x := by
  haveI := Fintype.ofFinite X
  have h : ∀ s : Finset X, s.Nonempty → ∃ m ∈ s, ∀ y ∈ s, m ≤ y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, hm, hmin⟩ := ih hs
        refine ⟨min a m, ?_, ?_⟩
        · rcases min_choice a m with h | h <;> simp [h, hm]
        · intro y hy
          simp only [Finset.mem_cons] at hy
          rcases hy with rfl | hy
          . exact Std.min_le_left
          . exact inf_le_of_right_le (hmin y hy)
  obtain ⟨m, _, hm⟩ := h Finset.univ Finset.univ_nonempty
  exact ⟨m, fun y _ => hm y (Finset.mem_univ y)⟩

/-- Exercise 8.5.8 (iii) -/
theorem WellFoundedLT.ofFinite {X:Type} [LinearOrder X] [Finite X] : WellFoundedLT X := by
  rw[WellFoundedLT.iff]
  intro A hA
  rw[← Set.nonempty_coe_sort] at hA
  apply IsMin.ofFinite 


example {X:Type} [LinearOrder X] [WellFoundedLT X] (A: Set X) : WellFoundedLT A := by
  have hX : WellFoundedLT X := by infer_instance
  rw [WellFoundedLT.iff] at hX ⊢
  intro B hB
  specialize hX B (by simpa)
  obtain ⟨⟨_, a, haB, rfl⟩, hx⟩ := hX
  refine ⟨⟨a, haB⟩, ?_⟩
  intro ⟨b, hbB⟩ hba
  exact hx (b := ⟨b, b, hbB, rfl⟩) hba

theorem WellFoundedLT.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) [hwell: WellFoundedLT A] (hAB: B ⊆ A) : WellFoundedLT B := by
  set hAlin : LinearOrder A := LinearOrder.mk hA
  set hBlin : LinearOrder B := LinearOrder.mk (hA.subset hAB)
  rw [iff' hA] at hwell; rw [iff' (hA.subset hAB)]; intro C hC
  have ⟨ ⟨ ⟨ x, hx ⟩, hx' ⟩, hmin ⟩ := hwell ((B.embeddingOfSubset _ hAB) '' C) (by aesop)
  simp at hx'; choose y hy hyC this using hx'; use ⟨ _, hyC ⟩
  have hyx : y = x := congrArg Subtype.val this
  subst hyx
  intro ⟨ ⟨ a, ha_B ⟩, ha_C ⟩ h
  exact hmin (b := ⟨ ⟨ a, hAB ha_B ⟩, ⟨ ⟨ a, ha_B ⟩, ha_C, rfl ⟩ ⟩) h

/-- Proposition 8.5.10 / Exercise 8.5.10 -/
theorem WellFoundedLT.strong_induction {X:Type} [LinearOrder X] [WellFoundedLT X] {P:X → Prop}
  (h: ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
    set Y : Set X := {n | ∃m, ¬ P m ∧ m ≤ n}
    suffices hY : Y = ∅  by 
      contrapose! hY with hn
      choose n hn using hn
      use n; simp[Y]; use n
    by_contra! hY
    obtain ⟨y,hy,hmin⟩ :=  wellFounded_lt.has_min Y hY
    simp[Y] at hy
    choose m hPm hmy using hy
    have hcon : ∀ x < y, P x := by
      by_contra! hcon
      choose x hxy hPx using hcon
      specialize hmin x (by simp[Y]; use x)
      contradiction
    have hmy : m = y := by
      obtain (hlt|rfl):= hmy.lt_or_eq'
      . specialize hcon m hlt; contradiction
      rfl
    specialize h y hcon
    rw[hmy] at hPm
    contradiction

/-- Definition 8.5.12 (Upper bounds and strict upper bounds) -/
abbrev IsUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  ∀ y ∈ A, y ≤ x

/-- Connection with Mathlib's {name}`upperBounds` -/
theorem IsUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsUpperBound A x ↔ x ∈ upperBounds A := by simp [IsUpperBound, upperBounds]

abbrev IsStrictUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  IsUpperBound A x ∧ x ∉ A

theorem IsStrictUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ ∀ y ∈ A, y < x := by
    simp[IsStrictUpperBound,IsUpperBound]
    constructor
    . intro ⟨hy,hxA⟩ 
      peel hy with y hyA hle
      obtain (rfl|hlt) := hle.eq_or_lt
      . contradiction
      assumption
    intro h
    split_ands
    . peel h; apply le_of_lt this
    by_contra hxA
    specialize h x hxA
    simp at h

theorem IsStrictUpperBound.iff' {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ x ∈ upperBounds A \ A := by
  simp [IsStrictUpperBound, IsUpperBound.iff]

example : IsUpperBound (.Icc 1 2: Set ℝ) 2 := by
  simp[IsUpperBound]

example : ¬ IsStrictUpperBound (.Icc 1 2: Set ℝ) 2 := by
  simp[IsStrictUpperBound]

example : IsStrictUpperBound (.Icc 1 2: Set ℝ) 3 := by
  simp[IsStrictUpperBound,IsUpperBound ]
  split_ands
  . grind
  linarith


/-- A convenient way to simplify the notion of having {name}`x₀` as a minimal element. -/
theorem IsMin.iff_lowerbound {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) (x₀ : X) : (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩:Y)) ↔ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . rintro ⟨ hx₀, hmin ⟩; simp [IsMin, hx₀] at *
    peel hmin with x hx _; specialize hY ⟨ _, hx ⟩ ⟨ _, hx₀ ⟩; aesop
  intro h; use h.1; simp [IsMin]; aesop

theorem IsMin.iff_lowerbound' {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) : (∃ x₀ : Y, IsMin x₀) ↔ ∃ x₀, x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . intro ⟨ ⟨ x₀, hx₀ ⟩, hmin ⟩
    have : ∃ (hx₀ : x₀ ∈ Y), IsMin (⟨ _, hx₀ ⟩:Y) := by use hx₀
    rw [iff_lowerbound hY x₀] at this; use x₀
  intro ⟨ x₀, hx₀, hmin ⟩; choose hx₀ _ using (iff_lowerbound hY x₀).mpr ⟨ hx₀, hmin ⟩; use ⟨ _, hx₀ ⟩

/-- Exercise 8.5.11 -/
example {X:Type} [PartialOrder X] {Y Y':Set X} (hY: IsTotal Y) (hY': IsTotal Y') (hY_well: WellFoundedLT Y) (hY'_well: WellFoundedLT Y') (hYY': IsTotal (Y ∪ Y': Set X)) : WellFoundedLT (Y ∪ Y': Set X) := by
  rw [WellFoundedLT.iff' hYY']
  rw [WellFoundedLT.iff' hY] at hY_well
  rw [WellFoundedLT.iff' hY'] at hY'_well
  intro A hA
  let AY  : Set Y  := {y | ⟨y.val, Or.inl y.property⟩ ∈ A}
  let AY' : Set Y' := {y | ⟨y.val, Or.inr y.property⟩ ∈ A}
  have le_of_isMin {Z : Set X} (hZ : IsTotal Z) {B : Set Z} {m : B} (hm : IsMin m) :
      ∀ b ∈ B, m.val.val ≤ b.val := by
    intro b hb
    rcases hZ m.val b with hmb | hbm
    · exact hmb
    · exact hm (b := ⟨b, hb⟩) hbm
  by_cases hAY : AY.Nonempty
  · obtain ⟨⟨m₁, hm₁_mem⟩, hm₁_min⟩ := hY_well AY hAY
    by_cases hAY' : AY'.Nonempty
    · 
      obtain ⟨⟨m₂, hm₂_mem⟩, hm₂_min⟩ := hY'_well AY' hAY'
      rcases hYY' ⟨m₁.val, Or.inl m₁.property⟩ ⟨m₂.val, Or.inr m₂.property⟩ with h12 | h21
      · refine ⟨⟨⟨m₁.val, Or.inl m₁.property⟩, hm₁_mem⟩, ?_⟩
        intro ⟨b, hbA⟩ _
        rcases b.property with hbY | hbY'
        · exact le_of_isMin hY hm₁_min ⟨b.val, hbY⟩ hbA
        · exact show m₁.val ≤ b.val from le_trans h12 (le_of_isMin hY' hm₂_min ⟨b.val, hbY'⟩ hbA)
      · refine ⟨⟨⟨m₂.val, Or.inr m₂.property⟩, hm₂_mem⟩, ?_⟩
        intro ⟨b, hbA⟩ _
        rcases b.property with hbY | hbY'
        · exact show m₂.val ≤ b.val from le_trans h21 (le_of_isMin hY hm₁_min ⟨b.val, hbY⟩ hbA)
        · exact le_of_isMin hY' hm₂_min ⟨b.val, hbY'⟩ hbA
    · 
      refine ⟨⟨⟨m₁.val, Or.inl m₁.property⟩, hm₁_mem⟩, ?_⟩
      intro ⟨b, hbA⟩ _
      rcases b.property with hbY | hbY'
      · exact le_of_isMin hY hm₁_min ⟨b.val, hbY⟩ hbA
      · exact False.elim (hAY' ⟨⟨b.val, hbY'⟩, hbA⟩)
  · 
    have hAY' : AY'.Nonempty := by
      obtain ⟨a, haA⟩ := hA
      rcases a.property with haY | haY'
      · exact False.elim (hAY ⟨⟨a.val, haY⟩, haA⟩)
      · exact ⟨⟨a.val, haY'⟩, haA⟩
    obtain ⟨⟨m₂, hm₂_mem⟩, hm₂_min⟩ := hY'_well AY' hAY'
    refine ⟨⟨⟨m₂.val, Or.inr m₂.property⟩, hm₂_mem⟩, ?_⟩
    intro ⟨b, hbA⟩ _
    rcases b.property with hbY | hbY'
    · exact False.elim (hAY ⟨⟨b.val, hbY⟩, hbA⟩)
    · exact le_of_isMin hY' hm₂_min ⟨b.val, hbY'⟩ hbA

/-- Lemma 8.5.14 -/
theorem WellFoundedLT.partialOrder {X:Type} [PartialOrder X] (x₀ : X) : ∃ Y : Set X, IsTotal Y ∧ WellFoundedLT Y ∧ (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩: Y)) ∧ ¬ ∃ x, IsStrictUpperBound Y x := by
  -- This proof is based on the original text with some technical simplifications.
  -- The class of well-ordered subsets `Y` of `X` that contain `x₀` as a minimal element is not named in the text,
  -- but it is convenient to give it a name (`Ω₀`) for the formalization.  Here we use `IsMin.iff_lowerbound` to
  -- simplify the notion of minimality.
  let Ω₀ := { Y : Set X | IsTotal Y ∧ WellFoundedLT Y ∧ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x}
  suffices : ∃ Y ∈ Ω₀, ¬ ∃ x, IsStrictUpperBound Y x
  . have ⟨ Y, ⟨ hY, hY'⟩, hstrict ⟩ := this; use Y,hY
    rw [IsMin.iff_lowerbound hY x₀]; tauto
  by_contra! hs
  let s : Ω₀ → X := fun Y ↦ (hs Y Y.property).choose
  replace hs (Y:Ω₀) : IsStrictUpperBound Y (s Y) := (hs Y Y.property).choose_spec

  have hpt: {x₀} ∈ Ω₀ := by
    have htotal : IsTotal ({x₀}: Set X) := by simp [IsTotal]
    let _lin : LinearOrder ({x₀}: Set X) := LinearOrder.mk htotal
    simp [Ω₀, htotal]; apply WellFoundedLT.ofFinite
  let pt : Ω₀ := ⟨ _, hpt ⟩

  -- The operation of sending a set `Y` in `Ω₀` to the smaller set `{y ∈ Y.val | y < x}`, which is also
  -- in `Ω₀` if `x ∈ Y.val \ {x₀}`, is not named explicitly in the text, but we give it a name `F` for
  -- the formalization.
  -- 对所有的y，从x处切开，前半截（不含x）依然在Ω₀ 里面
  have hF {Y:Set X} (hY: Y ∈ Ω₀) {x:X} (hxy : x ∈ Y \ {x₀}) : {y ∈ Y | y < x} ∈ Ω₀ := by
    simp [Ω₀, IsTotal] at hY ⊢; choose _ hmin using hY.2.2; simp_all
    split_ands
    . convert WellFoundedLT.subset (hwell := hY.2) (B := {y ∈ Y | y < x}) _ _
      . intro ⟨ _, _ ⟩ ⟨ _, _ ⟩; simp; solve_by_elim [hY.1]
      intro _; simp; tauto
    have := hmin _ hxy.1; contrapose! hxy; order
  classical
  -- 构造一个函数把Y从x处切开，如果x不在Y里面则直接切到 {x₀}
  let F : Ω₀ → X → Ω₀ := fun Y x ↦ if hxy : x ∈ Y.val \ {x₀} then ⟨ {y ∈ (Y:Set X) | y < x}, hF Y.property hxy ⟩ else pt
  replace hF {Y : Ω₀} {x : X} (hxy : x ∈ (Y:Set X) \ {x₀}) : F Y x = { y ∈ (Y:Set X) | y < x } := by
    simp_all [F]

  -- The set `Ω` captures the notion of a `good set`.
  set Ω := { Y : Ω₀ | ∀ x ∈ (Y:Set X) \ {x₀}, x = s (F Y x) }
  have hΩ : pt ∈ Ω := by
    simp[Ω]
    intro x hx; simp[pt] at hx
    simp[hx]
  -- Exercise 8.5.13
  have ex_8_5_13 {Y Y':Ω} (x:X) (h: x ∈ (Y':Set X) \ Y) : IsStrictUpperBound Y x := by
    obtain ⟨hY_tot, hY_well, hY_x₀, hY_min⟩ := Y.val.property
    set I := ((Y : Set X) ∩ (Y' : Set X) : Set X)
    -- 辅助引理：良序集 Z ∈ Ω 的任意非空子集 D 都有最小元
    have exists_min {Z : Ω} {D : Set X} (hDZ : D ⊆ Z) (hD : D.Nonempty) :
        ∃ d ∈ D, ∀ y ∈ D, d ≤ y := by
      have hD_tot : IsTotal D := Z.val.property.1.subset hDZ
      have hD_well : WellFoundedLT D :=
        WellFoundedLT.subset (hwell := Z.val.property.2.1) Z.val.property.1 hDZ
      rw [← IsMin.iff_lowerbound' hD_tot]
      rw [WellFoundedLT.iff' hD_tot] at hD_well
      obtain ⟨a, ha⟩ := hD
      obtain ⟨⟨d, _⟩, hd⟩ := hD_well Set.univ ⟨⟨a, ha⟩, trivial⟩
      exact ⟨d, fun b hb => hd (b := ⟨b, trivial⟩) hb⟩

    -- 1. 交集 I 属于 Ω₀（全序、良序、以 x₀ 为最小元）
    have hI₀ : I ∈ Ω₀ := by
      have hIY : I ⊆ Y := Set.inter_subset_left
      refine ⟨hY_tot.subset hIY,
        WellFoundedLT.subset hY_tot hIY,
        ⟨hY_x₀, Y'.val.property.2.2.1⟩,
        ?_⟩
      intro z hzI
      exact hY_min _ (hIY hzI)

    -- 2. 对任意 i ∈ I，Y 和 Y' 在 i 之前的初段完全重合
    have h_init : ∀ i : I,
        {y ∈ (Y : Set X) | y ≤ i} = {y' ∈ (Y' : Set X) | y' ≤ i} := by
      letI : LinearOrder I := LinearOrder.mk hI₀.1
      haveI : WellFoundedLT I := hI₀.2.1
      apply WellFoundedLT.strong_induction
      intro ⟨n, ⟨hnY, hnY'⟩⟩ hind
      -- 基本情形：n = x₀
      by_cases hn₀ : n = x₀
      · simp only [hn₀]
        have h_sing {Z : Ω} : {y : X | y ∈ (Z : Set X) ∧ y ≤ x₀} = {x₀} := by
          obtain ⟨hZ₀, hZmin⟩ := Z.val.property.2.2
          ext y; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨hyZ, hy⟩ => le_antisymm hy (hZmin y hyZ), fun h => h.symm ▸ ⟨hZ₀, le_rfl⟩⟩
        exact h_sing.trans h_sing.symm
      -- 归纳情形：n ≠ x₀，只需证严格初段 A = A'
      set A  : Set X := {y ∈ (Y : Set X)  | y < n}
      set A' : Set X := {y ∈ (Y' : Set X) | y < n}
      suffices hAA' : A = A' by
        ext y; simp only [Set.mem_setOf_eq]
        constructor <;> intro ⟨hy, hyn⟩
        · rcases hyn.eq_or_lt with rfl | hlt
          · exact ⟨hnY', le_rfl⟩
          · have : y ∈ A' := hAA' ▸ ⟨hy, hlt⟩
            exact ⟨this.1, le_of_lt this.2⟩
        · rcases hyn.eq_or_lt with rfl | hlt
          · exact ⟨hnY, le_rfl⟩
          · have : y ∈ A := hAA'.symm ▸ ⟨hy, hlt⟩
            exact ⟨this.1, le_of_lt this.2⟩
      set S : Set X := A ∩ A'
      have hS₀ : S ∈ Ω₀ := by
        have hSY : S ⊆ Y := fun _ hz => hz.1.1
        have hx₀S : x₀ ∈ S := by
          have hx₀_lt : x₀ < n := lt_of_le_of_ne (hY_min n hnY) (Ne.symm hn₀)
          exact ⟨⟨hY_x₀, hx₀_lt⟩, ⟨Y'.val.property.2.2.1, hx₀_lt⟩⟩
        exact ⟨hY_tot.subset hSY, WellFoundedLT.subset hY_tot hSY, hx₀S, fun z hz => hY_min z (hSY hz)⟩
      -- 对称引理 A：若 {y ∈ U | y < n} \ {y ∈ V | y < n} 非空，其最小元 d 满足 d = s S
      have h_diff_eq_s {U V : Ω}
          (hS_eq : S = {y ∈ (U : Set X) | y < n} ∩ {y ∈ (V : Set X) | y < n})
          (hind_UV : ∀ y, y ∈ (U : Set X) → y ∈ (V : Set X) → y < n →
            {z ∈ (U : Set X) | z ≤ y} = {z ∈ (V : Set X) | z ≤ y})
          (hne : ({y ∈ (U : Set X) | y < n} \ {y ∈ (V : Set X) | y < n}).Nonempty) :
          ∃ d ∈ {y ∈ (U : Set X) | y < n} \ {y ∈ (V : Set X) | y < n}, d = s ⟨S, hS₀⟩ := by
        set D : Set X := {y ∈ (U : Set X) | y < n} \ {y ∈ (V : Set X) | y < n}
        have hDU : D ⊆ U := fun _ hz => hz.1.1
        obtain ⟨d, hd_mem, hd⟩ := exists_min hDU hne
        have hdU : d ∈ (U : Set X) := hDU hd_mem
        have hdV : d ∉ (V : Set X) := fun h => hd_mem.2 ⟨h, hd_mem.1.2⟩
        have hd₀ : d ≠ x₀ := fun h => hdV (h ▸ V.val.property.2.2.1)
        refine ⟨d, hd_mem, ?_⟩
        -- 只需证 S = F U d，然后用 U ∈ Ω 得 d = s (F U d) = s S
        have hSF : (⟨S, hS₀⟩ : Ω₀) = F U d := by
          apply Subtype.ext; dsimp only
          rw [hF ⟨hdU, hd₀⟩, hS_eq]
          ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · -- S ⊆ F U d：用归纳假设排掉 d ≤ y
            rintro ⟨⟨hyU, hyn⟩, ⟨hyV, _⟩⟩
            refine ⟨hyU, ?_⟩
            letI : LinearOrder (U : Set X) := LinearOrder.mk U.val.property.1
            by_contra hlt
            have hdy : d ≤ y := le_of_not_gt (a := (⟨d, hdU⟩ : (U : Set X))) (b := ⟨y, hyU⟩) hlt
            have heq := hind_UV y hyU hyV hyn
            have hd_in : d ∈ {z ∈ (V : Set X) | z ≤ y} := heq ▸ ⟨hdU, hdy⟩
            exact hdV hd_in.1
          · -- F U d ⊆ S：用 d 在 D 中的最小性推 y ∈ V
            rintro ⟨hyU, hyd⟩
            have hyn : y < n := lt_trans hyd hd_mem.1.2
            have hyV : y ∈ (V : Set X) := by
              by_contra hyV
              exact not_le_of_gt hyd (hd y ⟨⟨hyU, hyn⟩, fun h => hyV h.1⟩)
            exact ⟨⟨hyU, hyn⟩, ⟨hyV, hyn⟩⟩
        rw [hSF]
        exact U.property d ⟨hdU, hd₀⟩
      -- 对称引理 B：如果一边差集非空而另一边为空，则推出 d = n < n，矛盾
      have h_only_one {U V : Ω} {B B' : Set X}
          (hB : B = {y ∈ (U : Set X) | y < n}) (hB' : B' = {y ∈ (V : Set X) | y < n})
          (hnV : n ∈ (V : Set X)) (hB'S : B' = S)
          (hd : ∃ d ∈ B \ B', d = s ⟨S, hS₀⟩) : False := by
        obtain ⟨d, hd_mem, hds⟩ := hd
        have hSF : (⟨S, hS₀⟩ : Ω₀) = F V n := by
          apply Subtype.ext; dsimp only; rw [← hB'S, hB', hF ⟨hnV, hn₀⟩]
        rw [hSF, ← V.property n ⟨hnV, hn₀⟩] at hds
        have hdn : d < n := (hB ▸ hd_mem.1).2
        exact lt_irrefl n (hds ▸ hdn)
      -- 拆成四种情况
      have hind' : ∀ y, y ∈ (Y : Set X) → y ∈ (Y' : Set X) → y < n →
          {z ∈ (Y : Set X) | z ≤ y} = {z ∈ (Y' : Set X) | z ≤ y} :=
        fun y hyY hyY' hyn => hind ⟨y, hyY, hyY'⟩ hyn
      by_cases hAA' : (A \ A').Nonempty <;> by_cases hA'A : (A' \ A).Nonempty
      · -- 两个差集都非空：d₁ = s S = d₂，矛盾
        obtain ⟨d₁, hd₁, hfd₁⟩ := h_diff_eq_s rfl hind' hAA'
        obtain ⟨d₂, hd₂, hfd₂⟩ := h_diff_eq_s (Set.inter_comm _ _)
          (fun y hyY' hyY hyn => (hind' y hyY hyY' hyn).symm) hA'A
        rw [← hfd₂] at hfd₁
        exact False.elim (hd₁.2 (hfd₁ ▸ hd₂.1))
      · -- 只有 A \ A' 非空
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hA'A
        exact False.elim (h_only_one rfl rfl hnY' (Set.inter_eq_right.mpr hA'A).symm
          (h_diff_eq_s rfl hind' hAA'))
      · -- 只有 A' \ A 非空
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hAA'
        exact False.elim (h_only_one rfl rfl hnY (Set.inter_eq_left.mpr hAA').symm
          (h_diff_eq_s (Set.inter_comm _ _)
            (fun y hyY' hyY hyn => (hind' y hyY hyY' hyn).symm) hA'A))
      · -- 两个差集都为空：A = A'
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hAA' hA'A
        exact Set.Subset.antisymm hAA' hA'A

    -- 3. 对称引理：若 B \ A 非空，则其最小元 d 恰好等于 s (A ∩ B)
    have h_diff_min {A B : Ω} (hAB : ((B : Set X) \ (A : Set X)).Nonempty)
        (hI_AB : ((A : Set X) ∩ (B : Set X)) ∈ Ω₀)
        (h_init_AB : ∀ i : ((A : Set X) ∩ (B : Set X) : Set X),
          {y ∈ (A : Set X) | y ≤ i} = {y' ∈ (B : Set X) | y' ≤ i}) :
        ∃ d ∈ (B : Set X) \ (A : Set X),
          (∀ y ∈ (B : Set X) \ (A : Set X), d ≤ y) ∧ s ⟨_, hI_AB⟩ = d := by
      obtain ⟨d, hd_mem, hd⟩ := exists_min Set.diff_subset hAB
      refine ⟨d, hd_mem, hd, ?_⟩
      -- 只需证 s ⟨A ∩ B, hI_AB⟩ = d（思路：先证 F B d = A ∩ B）
      obtain ⟨hdB,hdnA⟩ := hd_mem 
      have hd₀ : d ∈ (B:Set X) \ {x₀} := by
        have hA₀ := A.val.property.2.2.1
        have hd₀ := ne_of_mem_of_not_mem hA₀ hdnA
        refine ⟨hdB, hd₀.symm⟩
      suffices hFB : F B d = ⟨(A:Set X) ∩ B, hI_AB⟩  by
        rw[← hFB];symm;
        exact B.property _ hd₀ 
      apply Subtype.ext; dsimp only
      rw [hF hd₀]
      ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      . 
        intro ⟨hyB,hyd⟩; refine ⟨?_,hyB⟩ 
        by_contra hyA
        have := hd _ ⟨hyB,hyA⟩ 
        order
      intro ⟨hyA,hyB⟩; refine ⟨hyB,?_⟩
      by_contra hyd
      letI : LinearOrder (B : Set X) := LinearOrder.mk B.val.property.1
      have hdy : d ≤ y := le_of_not_gt (a := (⟨d, hdB⟩ : (B : Set X))) (b := ⟨y, hyB⟩) hyd
      have heq := h_init_AB ⟨y, ⟨hyA,hyB⟩⟩   
      obtain ⟨hdA,_⟩  : d ∈ {z:X | z ∈ (A:Set X) ∧ z ≤ y} := heq ▸  ⟨hdB, hdy⟩
      contradiction
    -- 4. 对 (Y, Y') 应用对称引理，得到 D = Y' \ Y 的最小元 d = s I
    obtain ⟨d, hd_mem, hd, hsId⟩ := h_diff_min ⟨x, h⟩ hI₀ h_init
    have hId : ∀ i ∈ I, i < d := by
      rw [← hsId, ← IsStrictUpperBound.iff]; exact hs ⟨I, hI₀⟩
    -- 5. 主体证明：只需证 Y \ Y' 为空
    simp [IsStrictUpperBound, IsUpperBound]
    refine ⟨?_, h.2⟩
    suffices hD' : (Y : Set X) \ (Y' : Set X) = ∅ by
      intro y hy
      have hyI : y ∈ I := ⟨hy, by
        by_contra hy'
        exact Set.eq_empty_iff_forall_notMem.mp hD' y ⟨hy, hy'⟩⟩
      exact le_trans (le_of_lt (hId y hyI)) (hd x h)
    -- 反证：若 Y \ Y' 也非空，对 (Y', Y) 再用一次对称引理得 d' = s I = d，矛盾
    by_contra! hD'
    have hI'₀ : ((Y' : Set X) ∩ (Y : Set X)) ∈ Ω₀ := by rwa [Set.inter_comm]
    have h_init' : ∀ i : ((Y' : Set X) ∩ (Y : Set X) : Set X),
        {y ∈ (Y' : Set X) | y ≤ i} = {y' ∈ (Y : Set X) | y' ≤ i} := by
      intro ⟨i, hi⟩
      exact (h_init ⟨i, hi.symm⟩).symm
    obtain ⟨d', hd'_mem, _, hsId'⟩ := h_diff_min hD' hI'₀ h_init'
    have hdd' : d = d' := by
      rw [← hsId, ← hsId']
      congr 1
      exact Subtype.ext (Set.inter_comm _ _)
    exact hd_mem.2 (hdd' ▸ hd'_mem.1)


  have : IsTotal Ω := by
    unfold IsTotal; by_contra!; obtain ⟨ ⟨ ⟨ Y, hY1 ⟩, hY2 ⟩, ⟨ ⟨ Y', hY'1⟩, hY'2 ⟩, h1, h2 ⟩ := this
    simp_all [Set.not_subset]
    choose x₁ hx₁ hx₁' using h1; choose x₂ hx₂ hx₂' using h2
    observe h1 : IsStrictUpperBound Y x₂
    observe h2 : IsStrictUpperBound Y' x₁
    simp [IsStrictUpperBound.iff] at h1 h2
    specialize h1 _ hx₁; specialize h2 _ hx₂; order
  set Y_infty : Set X := ⋃ Y:Ω, Y
  have hmem : x₀ ∈ Y_infty := by simp [Y_infty]; use pt; grind
  have hmin {x:X} (hx: x ∈ Y_infty) : x₀ ≤ x := by
    rw[Set.mem_iUnion] at hx
    choose Y hY using hx
    exact Y.val.property.2.2.2 x hY
  have htotal : IsTotal Y_infty := by
    intro ⟨ x, hx ⟩ ⟨ x', hx'⟩; simp [Y_infty] at hx hx'
    obtain ⟨ Y, ⟨ hYΩ₀, hYΩ ⟩, hxY ⟩ := hx; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx'
    specialize this ⟨ _, hYΩ ⟩ ⟨ _, hY'Ω ⟩; simp [Ω₀] at this ⊢ hYΩ₀ hY'Ω₀
    obtain this | this := this
    . replace hY'Ω₀ := hY'Ω₀.1 ⟨ _, this hxY ⟩ ⟨ _, hxY' ⟩; simpa using hY'Ω₀
    replace hYΩ₀ := hYΩ₀.1 ⟨ _, hxY ⟩ ⟨ _, this hxY' ⟩; simpa using hYΩ₀
  have hwell : WellFoundedLT Y_infty := by
    rw [iff' htotal]; intro A ⟨ ⟨a, ha⟩, haA ⟩
    simp [Y_infty] at ha; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, haY ⟩ := ha
    simp [Ω₀, iff' hYΩ₀.1] at hYΩ₀
    choose b hb hbY hbmin using hYΩ₀.2.1 {x:Y | ∃ x':A, (x:X) = x'} (by use ⟨ _, haY ⟩; simp [ha, haA])
    simp at hbY; choose hbY_infty hbA using hbY
    rw [IsMin.iff_lowerbound' (IsTotal.subtype htotal)]
    use ⟨ _, hbY_infty ⟩, hbA; intro ⟨ x, hx ⟩ hxA
    simp [Y_infty] at hx ⊢; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx
    by_cases hxY : x ∈ Y
    · rcases hYΩ₀.1 ⟨b, hb⟩ ⟨x, hxY⟩ with hbx | hxb
      · exact hbx
      · exact hbmin (b := ⟨⟨x, hxY⟩, ⟨⟨⟨x, hx⟩, hxA⟩, rfl⟩⟩) hxb
    · have hsub : IsStrictUpperBound Y x :=
        ex_8_5_13 (Y := ⟨⟨Y, _⟩, hYΩ⟩) (Y' := ⟨⟨Y', hY'Ω₀⟩, hY'Ω⟩) x ⟨hxY', hxY⟩
      exact hsub.1 b hb
  have hY_inftyΩ₀ : Y_infty ∈ Ω₀ := by
    refine ⟨htotal,hwell,hmem,?_⟩ 
    intro x hx
    exact hmin hx
  set sY_infty : X := s ⟨ _, hY_inftyΩ₀ ⟩
  have hYs_total : IsTotal (Y_infty ∪ {sY_infty} : Set X) := by
    intro ⟨y1,hy1⟩ ⟨y2, hy2⟩    
    have hs_total := (hs ⟨_, hY_inftyΩ₀⟩ ).1
    obtain (hy1|hy1) := hy1 <;>
    obtain (hy2|hy2) := hy2
    . have := htotal ⟨y1,hy1⟩ ⟨y2,hy2⟩; simpa
    . simp at hy2
      left;simp[hy2]
      exact hs_total y1 hy1 
    . simp at hy1
      right; simp[hy1]
      exact hs_total y2 hy2
    simp at hy1 hy2
    simp [hy1,hy2]
  have hYs_well : WellFoundedLT (Y_infty ∪ {sY_infty} : Set X) := by
    rw [iff' hYs_total]
    intro A hA
    let A' : Set Y_infty := {y | ⟨y.val, Or.inl y.property⟩ ∈ A}
    rw [IsMin.iff_lowerbound' (IsTotal.subtype hYs_total)]
    by_cases hA' : A'.Nonempty
    · have hwell' := (iff' htotal).mp hwell
      obtain ⟨⟨y, hyA⟩, hymin⟩ := hwell' A' hA'
      refine ⟨⟨y.val, Or.inl y.property⟩, hyA, ?_⟩
      intro ⟨z, hz⟩ hzA
      rcases hz with hzY | rfl
      · rcases htotal y ⟨z, hzY⟩ with hyz | hzy
        · exact hyz
        · exact hymin (b := ⟨⟨z, hzY⟩, hzA⟩) hzy
      · exact (hs ⟨_, hY_inftyΩ₀⟩).1 y.val y.property
    · -- 边界情况：A' 为空，说明 A 中只含 sY_infty，它本身就是最小元
      obtain ⟨⟨a, ha⟩, haA⟩ := hA
      have ha_eq : a = sY_infty := by
        rcases ha with haY | rfl
        · exact False.elim (hA' ⟨⟨a, haY⟩, haA⟩)
        · rfl
      subst ha_eq
      refine ⟨⟨sY_infty, Or.inr rfl⟩, haA, ?_⟩
      intro ⟨z, hz⟩ hzA
      rcases hz with hzY | rfl
      · exact False.elim (hA' ⟨⟨z, hzY⟩, hzA⟩)
      · exact le_rfl
  have hYs_mem : x₀ ∈ Y_infty ∪ {sY_infty} := by
    left; exact hmem

  have hYs_min : ∀ x ∈ Y_infty ∪ {sY_infty}, x₀ ≤ x := by
    intro x hx
    obtain (hx|hx) := hx
    . exact hmin hx
    simp at hx;rw[hx]
    exact (hs ⟨_, hY_inftyΩ₀⟩).1 x₀ hmem
  have hYs_Ω₀ : (Y_infty ∪ {sY_infty}) ∈ Ω₀ := by
    simpa [-Set.union_singleton, Ω₀, hYs_total, hYs_well, hYs_mem]
  specialize hs ⟨ _, hY_inftyΩ₀ ⟩
  simp [IsStrictUpperBound.iff] at hs
  have hYs_Ω : ⟨ _, hYs_Ω₀ ⟩ ∈ Ω := by
    simp [Ω, -Set.mem_insert_iff, -and_imp]
    intro x hx hxx₀
    rcases hx with rfl | hx
    . unfold sY_infty; congr 1
      symm; apply Subtype.val_injective; convert hF _ using 1
      . ext; simp; constructor
        . grind
        rintro ⟨ _ | _, _ ⟩
        . order
        assumption
      simp; specialize hs (y := x₀) (by simp [hmem]); order
    have hx' := hx; simp [Y_infty] at hx'; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, hxY ⟩ := hx'
    have hYΩ' := hYΩ; simp [Ω] at hYΩ
    convert hYΩ _ hxY hxx₀ using 2
    apply Subtype.val_injective
    rw [hF, hF]
    . ext y; simp [Y_infty]; intro hyx; constructor
      . rintro (rfl | ⟨ Y', ⟨hY'Ω₀, hY'Ω⟩, hyY' ⟩)
        . specialize hs _ hx; order
        by_contra!
        specialize ex_8_5_13 (Y := ⟨_, hYΩ'⟩) (Y' := ⟨_, hY'Ω⟩) y (by grind)
        rw [IsStrictUpperBound.iff] at ex_8_5_13
        specialize ex_8_5_13 x (by simp [hxY]); order
      grind
    all_goals simp [hxY, hx, hxx₀]
  have hs_mem : sY_infty ∈ Y_infty := Set.mem_iUnion_of_mem ⟨ _, hYs_Ω ⟩ (by simp)
  specialize hs _ hs_mem; order


/-- Lemma 8.5.15 (Zorn's lemma) / Exercise 8.5.14 -/
theorem Zorns_lemma {X:Type} [PartialOrder X] [Nonempty X]
  (hchain: ∀ Y:Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) : ∃ x:X, IsMax x := by
    by_contra! h_no_max
    have h_sub (Y:Set X) : (∃ u, IsUpperBound Y u) → ∃ v, IsStrictUpperBound Y v:= by
      intro ⟨u,hu⟩ 
      specialize h_no_max u
      simp at h_no_max
      obtain ⟨v,hv⟩ := h_no_max 
      use v;constructor
      . simp[IsUpperBound] at ⊢ hu
        peel hu with y hy hyu
        order
      by_contra hvY
      specialize hu _ hvY
      order
    have x₀:X := ‹Nonempty X›.some
    obtain ⟨Y,hY_tot,hY_well,⟨hY_x₀,hY_min⟩,hy_no_sub⟩ :=  WellFoundedLT.partialOrder x₀
    have hY_ub := hchain Y ⟨hY_tot, ⟨x₀,hY_x₀⟩⟩ 
    have := h_sub _ hY_ub
    contradiction

/-- Exercise 8.5.1 -/
def empty_set_partial_order [h₀: LE Empty] : Decidable (∃ h : PartialOrder Empty, h.le = h₀.le) := by
  apply isTrue
  use PartialOrder.mk ?_ ?_ ?_
  <;> exact fun x ↦ x.elim

def empty_set_linear_order [h₀: LE Empty] : Decidable (∃ h : LinearOrder Empty, h.le = h₀.le) := by
  apply isTrue
  have : IsTotal Empty := by
    intro x;exact x.elim
  use LinearOrder.mk this
  exact funext fun x => x.elim

def empty_set_well_order [h₀: LT Empty]: Decidable (Nonempty (WellFoundedLT Empty)) := by
  apply isTrue
  exact ⟨⟨fun x => x.elim⟩⟩

/-- Exercise 8.5.2 -/
example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ ¬ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) := by
  refine ⟨Fin 3, ⟨fun x y => x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)⟩, ?_⟩
  dsimp [LE.le]; decide
example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x y:X, x ≤ y → y ≤ x → x = y) := by
  refine ⟨Bool, ⟨fun _ _ => True⟩, ?_⟩
  dsimp [LE.le]; decide
example : ∃ (X:Type) (h₀: LE X), (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x:X, x ≤ x) := by
  refine ⟨Unit, ⟨fun _ _ => False⟩, ?_⟩
  dsimp [LE.le]; decide

/-- Exercise 8.5.3: The divisibility ordering on PNat. -/
@[reducible] def PNat.divOrder : PartialOrder PNat where
  le x y := ∃ n : PNat, y = n * x
  lt x y := (∃ n : PNat, y = n * x) ∧ ¬∃ n : PNat, x = n * y
  le_refl a := by use 1;simp
  le_antisymm x y := by
    intro ⟨n,hn⟩ ⟨m,hm⟩ 
    have hxy : x ≥ y := by
      rw[hm];simp
    have hyx : y ≥ x := by
      rw[hn];simp
    order
  le_trans a b c:= by
    intro ⟨n,hn⟩ ⟨m,hm⟩  
    use n*m
    grind
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl

theorem PNat.divOrder_exists :
    ∃ (h₀ : PartialOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) :=
  ⟨PNat.divOrder, rfl⟩

theorem PNat.divOrder_not_linear :
    ¬∃ (h₀ : LinearOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) := by
      intro hlen 
      obtain ⟨h₀ ,hle⟩ := hlen 
      have := h₀.le_total 3 5
      simp[hle] at this
      rcases this with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
      replace hn := congr_arg PNat.val hn <;>
      simp at hn <;>
      omega

/-- Exercise 8.5.4 -/
example : ¬ ∃ x : {x:ℝ| x > 0}, IsMin x := by
  rintro ⟨⟨x, hx⟩, hxmin⟩
  have hx0 : 0 < x  := hx
  have h : x ≤ x / 2 := hxmin (b := ⟨x / 2, half_pos hx0⟩) (by show x / 2 ≤ x; linarith)
  linarith

/-- Exercise 8.5.5 -/
example {X Y:Type} [PartialOrder Y] (f:X → Y) :
    ∃ h₀: PartialOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y) := by
  refine ⟨{
    le := fun x y ↦ f x < f y ∨ x = y
    le_refl := fun x ↦ Or.inr rfl
    le_trans := by
      rintro x y z (hxy | rfl) (hyz | rfl)
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl hxy
      · exact Or.inl hyz
      · exact Or.inr rfl
    le_antisymm := by
      rintro x y (hxy | rfl) (hyx | h)
      · exact False.elim (lt_asymm hxy hyx)
      · exact h.symm
      · rfl
      · rfl
  }, rfl⟩

/-- Exercise 8.5.5 (b) -/
def Ex_8_5_5_b : Decidable (∀ (X Y:Type) (h: LinearOrder Y) (f:X → Y),
    ∃ h₀: LinearOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y)) := by
  apply isFalse
  intro H
  obtain ⟨h₀, hle⟩ := H Bool Unit inferInstance (fun _ ↦ ())
  have h := h₀.le_total true false
  change h₀.le true false ∨ h₀.le false true at h
  rw [hle] at h
  simp at h

/-- Exercise 8.5.5 (c): 补上单射假设 `Function.Injective f` -/
example {X Y:Type} [LinearOrder Y] (f:X → Y) (hf : Function.Injective f) :
    ∃ h₀: LinearOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y) := by
  let hpo : PartialOrder X := {
    le := fun x y ↦ f x < f y ∨ x = y
    le_refl := fun x ↦ Or.inr rfl
    le_trans := by
      rintro x y z (hxy | rfl) (hyz | rfl)
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl hxy
      · exact Or.inl hyz
      · exact Or.inr rfl
    le_antisymm := by
      rintro x y (hxy | rfl) (hyx | h)
      · exact False.elim (lt_asymm hxy hyx)
      · exact h.symm
      · rfl
      · rfl
  }
  classical
  refine ⟨{
    toPartialOrder := hpo
    le_total := fun x y ↦ by
      rcases lt_trichotomy (f x) (f y) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (hf h))
      · exact Or.inr (Or.inl h)
    toDecidableLE := Classical.decRel _
  }, rfl⟩

/-- Exercise 8.5.6 -/
abbrev OrderIdeals (X: Type) [PartialOrder X] : Set (Set X) := .Iic '' (.univ : Set X)


noncomputable def OrderIdeals.iso {X: Type} [PartialOrder X] : X ≃o OrderIdeals X := {
  toFun x := ⟨ .Iic x, by simp ⟩
  invFun s := s.property.choose
  left_inv := by
    intro x
    have h : Set.Iic (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose = Set.Iic x :=
      (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose_spec.2
    exact Set.Iic_injective h
  right_inv := by
    intro s
    apply Subtype.ext
    exact s.property.choose_spec.2
  map_rel_iff' := by
    intro a b
    exact Set.Iic_subset_Iic
  }

/-- Exercise 8.5.7 -/
example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMin x) (hy: IsMin y) : x = y := by
  obtain (hlt|rfl|hgt) := lt_trichotomy x y
  . rw[IsMin.iff,not_exists] at hy
    apply False.elim (hy x hlt)
  . rfl
  . rw[IsMin.iff,not_exists] at hx
    apply False.elim (hx y hgt)

example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMax x) (hy: IsMax y) : x = y := by
  obtain (hlt|rfl|hgt) := lt_trichotomy x y
  . rw[IsMax.iff,not_exists] at hx
    apply False.elim (hx y hlt)
  . rfl
  . rw[IsMax.iff,not_exists] at hy
    apply False.elim (hy x hgt)

/-- Exercise 8.5.9 -/
example {X:Type} [LinearOrder X] (hmin: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMin x) (hmax: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMax x) : Finite X := by
  by_contra hfin
  haveI : Infinite X := not_finite_iff_infinite.mp hfin
  -- 对任意有限集 s : Finset X，其补集 {x | x ∉ s} 非空，故可用 hmin 取出补集的最小元
  have hcompl_min (s : Finset X) : ∃ m : X, m ∉ s ∧ ∀ y : X, y ∉ s → m ≤ y := by
    have hne : {x : X | x ∉ s}.Nonempty := Infinite.exists_notMem_finset s
    obtain ⟨⟨m, hm⟩, hmin_m⟩ := hmin {x : X | x ∉ s} hne
    refine ⟨m, hm, fun y hy => ?_⟩
    rcases le_total m y with hmy | hym
    · exact hmy
    · exact hmin_m (b := ⟨y, hy⟩) hym
  let minOf (s : Finset X) : X := (hcompl_min s).choose
  have minOf_notMem (s : Finset X) : minOf s ∉ s := (hcompl_min s).choose_spec.1
  have minOf_le (s : Finset X) {y : X} (hy : y ∉ s) : minOf s ≤ y :=
    (hcompl_min s).choose_spec.2 y hy
  -- 归纳构造已选元素的有限集 G n，并令 F n = minOf (G n)
  let G : ℕ → Finset X := Nat.rec ∅ (fun _ s => insert (minOf s) s)
  let F : ℕ → X := fun n => minOf (G n)
  -- 证明 F 严格递增：对任意 n，F n < F (n + 1)
  have hF_step (n : ℕ) : F n < F (n + 1) := by
    have hnot : F (n + 1) ∉ insert (F n) (G n) := minOf_notMem (G (n + 1))
    rw [Finset.mem_insert, not_or] at hnot
    exact lt_of_le_of_ne (minOf_le (G n) hnot.2) (Ne.symm hnot.1)
  -- Set.range F 非空，由 hmax 必有最大元 F k，与 F k < F (k + 1) 矛盾
  obtain ⟨⟨_, k, rfl⟩, hkmax⟩ := hmax (Set.range F) ⟨F 0, 0, rfl⟩
  have hle : F (k + 1) ≤ F k := hkmax (b := ⟨F (k + 1), k + 1, rfl⟩) (le_of_lt (hF_step k))
  exact not_lt_of_ge hle (hF_step k)


/-- Exercise 8.5.12.  Here we make a copy of Mathlib's {name}`Lex` wrapper for lexicographical orderings.  This wrapper is needed
because products `X × Y` of ordered sets are given the default instance of the product partial order instead of
the lexicographical one. -/
def Lex' (α : Type) := α

instance Lex'.partialOrder {X Y: Type} [PartialOrder X] [PartialOrder Y] : PartialOrder (Lex' (X × Y)) := {
  le := fun ⟨ x, y ⟩ ⟨ x', y' ⟩ ↦ (x < x') ∨ (x = x' ∧ y ≤ y')
  le_refl := by
    intro ⟨x , y⟩ ; simp 
  le_antisymm := by
    intro ⟨x,y⟩ ⟨x',y'⟩  
    simp
    rintro (hx | hxy) (hx'|hxy')
    . order
    . order
    . order
    have hx : x = x' := hxy.1
    have hy : y = y' := by order
    simp[hx,hy]
    rfl

  le_trans := by
    intro ⟨x1,y1⟩ ⟨x2,y2⟩ ⟨x3,y3⟩    
    simp
    rintro (hx12| ⟨hx12,hy12⟩ ) (hx23|⟨hx23,hy23⟩ )
    . order
    . order
    . order
    simp[hx12,hx23]
    order
}

noncomputable instance Lex'.linearOrder {X Y:Type} [LinearOrder X] [LinearOrder Y] : LinearOrder (Lex' (X × Y)) := by
  apply LinearOrder.mk
  rintro ⟨x1,y1⟩ ⟨x2,y2⟩
  dsimp[LE.le]
  rcases lt_trichotomy x1 x2 with h | rfl | h <;> simp [*, le_total]

instance Lex'.WellFoundedLT {X Y:Type} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]:
  WellFoundedLT (Lex' (X × Y)) := by
    rw [WellFoundedLT.iff]
    intro A ha
    set XA : Set X := {x | ∃ a ∈ A, a.fst = x}
    have hXA : XA.Nonempty := ⟨ha.some.1, ha.some, ha.some_mem, rfl⟩
    -- 1. 从 XA 中取出最小的 x₀
    obtain ⟨x₀, hx₀XA, hx₀_min⟩ := wellFounded_lt.has_min XA hXA
    -- 2. 令 YA 为 A 中第一分量等于 x₀ 的所有 y，并取出最小的 y₀
    set YA : Set Y := {y | (x₀, y) ∈ A}
    have hYA : YA.Nonempty := by
      obtain ⟨⟨x, y⟩, hxyA, rfl⟩ := hx₀XA
      exact ⟨y, hxyA⟩
    obtain ⟨y₀, hy₀YA, hy₀_min⟩ := wellFounded_lt.has_min YA hYA
    -- 3. 证明 (x₀, y₀) 是 A 中的最小元
    refine ⟨⟨(x₀, y₀), hy₀YA⟩, ?_⟩
    intro ⟨⟨x, y⟩, hxyA⟩ _
    change x₀ < x ∨ x₀ = x ∧ y₀ ≤ y
    have hx₀_le : x₀ ≤ x := le_of_not_gt (hx₀_min x ⟨(x, y), hxyA, rfl⟩)
    rcases lt_or_eq_of_le hx₀_le with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, le_of_not_gt (hy₀_min y hxyA)⟩




/-- Exercise 8.5.15 -/
theorem inj_trichotomy {X Y : Type}
    (h : ¬∃ f : X → Y, Function.Injective f) :
    ∃ g : Y → X, Function.Injective g := by
      let PC : Set (X × Y) → Prop := fun F ↦ 
        ∀ x₁ y₁ x₂ y₂, (x₁, y₁) ∈ F → (x₂, y₂) ∈ F → (x₁ = x₂ ↔ y₁ = y₂)
      let Bi  := {F | PC F}
      haveI : Nonempty Bi := by
        use ∅; simp[Bi,PC]
      have h_chain : ∀ BiFs : Set Bi, ((IsTotal BiFs) ∧ BiFs.Nonempty) → ∃ f, IsUpperBound BiFs f := by
        intro BiFs ⟨hBiFs, hne⟩ 
        let fu := ⋃ (f ∈ BiFs), f.val
        have hfu : PC fu := by
          intro x₁ y₁ x₂ y₂ hf₁ hf₂ 
          -- agy: 这个hfu 肯定是对的，但是mem_iUnion好像不是这么用的？
          simp only [fu, Set.mem_iUnion] at hf₁ hf₂
          obtain ⟨f₁, hf₁_mem, hxy₁⟩ := hf₁
          obtain ⟨f₂, hf₂_mem, hxy₂⟩ := hf₂
          rcases hBiFs ⟨f₁, hf₁_mem⟩ ⟨f₂, hf₂_mem⟩ with h12 | h21
          · exact f₂.property x₁ y₁ x₂ y₂ (h12 hxy₁) hxy₂
          · exact f₁.property x₁ y₁ x₂ y₂ hxy₁ (h21 hxy₂)
        use ⟨_, hfu⟩ 
        intro f hf
        -- agy: Union当然是子集
        exact Set.subset_biUnion_of_mem hf
      obtain ⟨fm, hfm_max⟩ := Zorns_lemma h_chain 
      have hfm_bi := fm.property
      dsimp[Bi,PC] at hfm_bi
      have h_no_inj : ∃ x, ∀ p ∈ fm.val, p.1 ≠ x := by
        by_contra! hinj
        let f := fun x ↦ (hinj x).choose.2
        have hf : ∀ x, (x, f x) ∈ fm.val := by
          -- agy： 显然是对的但是这个语法不会
          intro x
          obtain ⟨hp_mem, hp_fst⟩ := (hinj x).choose_spec
          have heq : (x, f x) = (hinj x).choose := Prod.ext hp_fst.symm rfl
          rwa [heq]
        have hf : Function.Injective f := by
          intro x₁ x₂ heq;grind
        exact not_exists.mp h _ hf

      have h_full : ∀ y, ∃ p ∈ fm.val, p.2 = y := by
        by_contra! h_not_full
        obtain ⟨x,hx⟩ := h_no_inj 
        obtain ⟨y,hy⟩ := h_not_full
        let fm' := fm.val ∪ {(x,y)}
        have hfm' : PC fm' := by
          intro x₁ y₁ x₂ y₂ hp₁ hp₂ 
          obtain (hp₁ | hp₁ ):= Set.mem_or_mem_of_mem_union hp₁ <;>
          obtain (hp₂ | hp₂ ):= Set.mem_or_mem_of_mem_union hp₂ <;>
          grind
        have hfm'_max : fm < ⟨_,hfm'⟩ := by
          -- agy: 因为是真子集关系
          refine lt_of_le_of_ne Set.subset_union_left ?_
          intro heq
          have hmem : (x, y) ∈ fm.val := by
            rw [congr_arg Subtype.val heq]
            exact Set.mem_union_right _ rfl
          exact hx (x, y) hmem rfl
        simp[IsMax.iff] at hfm_max
        have := hfm_max fm' hfm' 
        contradiction
      let g := fun y ↦ (h_full y).choose.1
      use g
      -- agy: 和上面h_no_inj 一样
      have hg : ∀ y, (g y, y) ∈ fm.val := by
        intro y
        obtain ⟨hp_mem, hp_snd⟩ := (h_full y).choose_spec
        have heq : (g y, y) = (h_full y).choose := Prod.ext rfl hp_snd.symm
        rwa [heq]
      intro y₁ y₂ heq
      exact (hfm_bi (g y₁) y₁ (g y₂) y₂ (hg y₁) (hg y₂)).mp heq



/-- Exercise 8.5.16: The set of partial orderings on X, ordered by "coarser than",
is itself a partial order. -/
instance PartialOrder.coarserOrder (X : Type) : PartialOrder (PartialOrder X) where
  le p1 p2 := ∀ x y : X, p1.le x y → p2.le x y
  le_refl := by simp
  le_trans p1 p2 p3 h12 h23 := fun x y h => h23 x y (h12 x y h)
  le_antisymm p1 p2 h12 h21 := by ext x y; exact ⟨h12 x y, h21 x y⟩

/-- The divisibility ordering on PNat is coarser than the usual ordering. -/
example : PNat.divOrder ≤ (inferInstance : PartialOrder PNat) := by
  intro x y h
  obtain ⟨n, rfl⟩ := h
  show x ≤ n * x
  exact Nat.le_mul_of_pos_left x n.pos

/-- The discrete ordering (x ≤ y ↔ x = y) is the unique minimal element. -/
@[reducible] def PartialOrder.discrete (X : Type) : PartialOrder X where
  le x y := x = y
  le_refl := fun _ ↦ rfl
  le_antisymm := fun _ _ h _ ↦ h
  le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2

theorem PartialOrder.discrete_isBot (X : Type) (p : PartialOrder X) :
    PartialOrder.discrete X ≤ p := by
      simp[LE.le]


theorem PartialOrder.discrete_isMin (X : Type) :
    @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE
      (PartialOrder.discrete X) := by
        intro p _
        exact discrete_isBot X p

theorem PartialOrder.discrete_unique_min (X : Type) (p : PartialOrder X)
    (h : @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE p) :
    p = discrete X := by
      apply (coarserOrder X).le_antisymm
      . exact h (discrete_isBot X p)
      . exact discrete_isBot X p


/-- A partial ordering is maximal in the coarser order iff it is total. -/
theorem PartialOrder.isMax_iff_isTotal (X : Type) (p : PartialOrder X) :
    @IsMax (PartialOrder X) (coarserOrder X).toPreorder.toLE p ↔
    @IsTotal X p := by
      constructor
      . intro hmax
        intro x₁ x₂
        by_contra! ⟨hnle, hnge⟩ 
        let qle (x y : X) : Prop := p.le x y ∨ (p.le x x₁ ∧ p.le x₂ y)
        let q : PartialOrder X := {
          le := qle
          lt := fun x y ↦ qle x y ∧ ¬ qle y x
          le_refl := by simp [qle]
          le_trans x y z := by
            dsimp only [qle]
            rintro (hp | ⟨hxx₁, hx₂y⟩) <;>
            rintro (hq | ⟨hyx₁, hx₂z⟩) <;>
            try order
            · right; constructor <;> order
            · right; constructor <;> order
          le_antisymm x y := by
            rintro (hp | ⟨hxx₁, hx₂x⟩) <;>
            rintro (hq | ⟨hyx₁, hx₂y⟩) <;> order
        }
        have : p < q := by
          simp[LT.lt]
          constructor
          . intro x y hxy
            simp[LE.le,q,qle,hxy]
          use x₁,x₂ 
          simp[LE.le,q,qle,hnle,p.le_refl]
        simp[IsMax.iff] at hmax
        exact hmax _ this
      intro h_tot q hpq
      simp [LE.le] at hpq
      intro x y hqxy
      rcases h_tot x y with hpxy | hpyx
      · exact hpxy
      · have hqyx : q.le y x := hpq y x hpyx
        have hxy : x = y := q.le_antisymm x y hqxy hqyx
        rw [hxy]
        exact p.le_refl y
            


/-- Any partial ordering extends to a total ordering (by Zorn's lemma). -/
theorem PartialOrder.extends_to_total (X : Type) (p : PartialOrder X) :
    ∃ q : PartialOrder X, p ≤ q ∧ @IsTotal X q := by 
      #check Zorns_lemma
      #check WellFoundedLT.partialOrder
      -- 好像不能直接用到Zorn's lemma 的结论？
      -- 用了类似的证明方法：
      -- 用 WellFoundedLT.partialOrder 搞出一个从p出发，没有strict upper bound 的链
      -- 使用这条链所有元素的union作为q,证明q是total的
      -- 如果直接用 Zorn's lemma 的话确实能

      sorry

-- /-- Exercise 8.5.17: Use Zorn's lemma to reprove Exercise 8.4.2 -/
-- theorem exists_set_singleton_intersect' {I U : Type} {X : I → Set U}
--     (h : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
--     ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by sorry

-- /-- Exercise 8.5.18 -/
-- theorem hausdorff_of_zorns_lemma {X : Type} [PartialOrder X] :
--     ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M := by sorry

-- theorem zorns_lemma_of_hausdorff {X : Type} [PartialOrder X] [Nonempty X]
--     (hhausdorff : ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M)
--     (hchain : ∀ Y : Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) :
--     ∃ x : X, IsMax x := by sorry

-- /-- Exercise 8.5.19: A well-ordered subset of X: a subset with a linear order and
-- well-foundedness. -/
-- structure WellOrderedSubset (X : Type) where
--   carrier : Set X
--   ord : LinearOrder carrier
--   wf : @WellFoundedLT carrier ord.toLT

-- /-- (W, ≤) is an initial segment of (W', ≤') if W ⊆ W', the orderings agree on W,
-- and W = \{y ∈ W' : y <' x\} for some x ∈ W'. -/
-- def WellOrderedSubset.IsInitialSegment {X : Type}
--     (W W' : WellOrderedSubset X) : Prop :=
--   ∃ x : W'.carrier,
--     W.carrier = Subtype.val '' {z : W'.carrier | W'.ord.lt z x} ∧
--     ∀ (a b : W.carrier) (ha : a.1 ∈ W'.carrier) (hb : b.1 ∈ W'.carrier),
--       W.ord.le a b ↔ W'.ord.le ⟨a, ha⟩ ⟨b, hb⟩

-- theorem WellOrderedSubset.IsInitialSegment.subset {X : Type}
--     {W W' : WellOrderedSubset X} (h : W.IsInitialSegment W') :
--     W.carrier ⊂ W'.carrier := by sorry

-- /-- The ordering on well-ordered subsets: equal or initial segment. -/
-- instance WellOrderedSubset.instPartialOrder (X : Type) :
--     PartialOrder (WellOrderedSubset X) where
--   le W W' := W = W' ∨ W.IsInitialSegment W'
--   le_refl := fun W ↦ Or.inl rfl
--   le_antisymm := by
--     intro W W' h1 h2
--     rcases h1 with rfl | h1
--     · rfl
--     rcases h2 with rfl | h2
--     · rfl
--     exact (h1.subset.asymm h2.subset).elim
--   le_trans := by sorry

-- /-- The empty well-ordered subset. -/
-- def WellOrderedSubset.empty (X : Type) : WellOrderedSubset X where
--   carrier := ∅
--   ord := { PartialOrder.discrete (∅ : Set X) with
--     le_total := fun ⟨_, h⟩ ↦ h.elim
--     toDecidableLE := fun ⟨_, h⟩ ↦ h.elim }
--   wf := ⟨⟨fun ⟨_, h⟩ ↦ h.elim⟩⟩

-- theorem WellOrderedSubset.empty_isMin (X : Type) :
--     @IsMin (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE
--       (empty X) := by sorry

-- /-- The maximal elements are precisely the well-orderings of all of X. -/
-- theorem WellOrderedSubset.isMax_iff_full (X : Type) (W : WellOrderedSubset X) :
--     @IsMax (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE W ↔
--     W.carrier = Set.univ := by sorry

-- /-- The well-ordering principle: every set has a well-ordering. -/
-- theorem well_ordering_principle (X : Type) :
--     ∃ (l : LinearOrder X), @WellFoundedLT X l.toLT := by sorry

-- /-- Well-ordering principle implies axiom of choice. Well-order the disjoint union
-- `Σ i, X i`, then pick the minimum of each fiber. -/
-- theorem axiom_of_choice_of_well_ordering
--     (hwo : ∀ T : Type, ∃ (l : LinearOrder T), @WellFoundedLT T l.toLT)
--     {I : Type} {X : I → Type} (hne : ∀ i, Nonempty (X i)) :
--     Nonempty (∀ i, X i) := by sorry

-- /-- Exercise 8.5.20 -/
-- theorem maximal_disjoint_subcollection {X : Type} (Ω : Set (Set X)) (hne : ∅ ∉ Ω) :
--     ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
--       (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty) := by sorry

-- /-- The maximal disjoint subcollection property implies Exercise 8.4.2, hence is
-- equivalent to the axiom of choice. -/
-- theorem exists_set_singleton_intersect_of_maximal_disjoint
--     (hmds : ∀ (X : Type) (Ω : Set (Set X)), ∅ ∉ Ω →
--       ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
--         (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty))
--     {I U : Type} {X : I → Set U}
--     (h : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
--     ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by sorry

end Chapter8
