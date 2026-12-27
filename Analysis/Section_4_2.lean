import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 4.2

This file is a translation of Section 4.2 of Analysis I to Lean 4.
All numbering refers to the original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of the "Section 4.2" rationals, `Section_4_2.Rat`, as formal quotients `a // b` of
  integers `a b:ℤ`, up to equivalence.  (This is a quotient of a scaffolding type
  `Section_4_2.PreRat`, which consists of formal quotients without any equivalence imposed.)

- Field operations and order on these rationals, as well as an embedding of {lean}`ℕ` and {lean}`ℤ`.

- Equivalence with the Mathlib rationals {name}`_root_.Rat` (or {lean}`ℚ`), which we will use going forward.

Note: here (and in the sequel) we use Mathlib's natural numbers {lean}`ℕ` and integers {lean}`ℤ` rather than
the Chapter 2 natural numbers and Section 4.1 integers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Section_4_2

structure PreRat where
  numerator : ℤ
  denominator : ℤ
  nonzero : denominator ≠ 0

/-- Exercise 4.2.1 -/
instance PreRat.instSetoid : Setoid PreRat where
  r a b := a.numerator * b.denominator = b.numerator * a.denominator
  iseqv := {
    refl := by simp
    symm := by
      rintro ⟨x1,x2,hx⟩ ⟨y1,y2,hy⟩; simp;
      intro h;simp[h]
    trans := by
      rintro ⟨x1,x2,hx⟩ ⟨y1,y2,hy⟩ ⟨z1,z2,hz⟩ ; simp;
      intro hxy hyz
      have hxyz : (x1 * z2) * y2 = (z1 * x2) * y2 := by
        calc
          _ = x1 * y2 * z2 := by ring
          _ = y1 * z2 * x2 := by rw[hxy];ring
          _ = _ := by rw[hyz];ring
      simpa[hy] using hxyz
    }

@[simp]
theorem PreRat.eq (a b c d:ℤ) (hb: b ≠ 0) (hd: d ≠ 0) :
    (⟨ a,b,hb ⟩: PreRat) ≈ ⟨ c,d,hd ⟩ ↔ a * d = c * b := by rfl

abbrev Rat := Quotient PreRat.instSetoid

/-- We give division a "junk" value of 0//1 if the denominator is zero -/
abbrev Rat.formalDiv (a b:ℤ) : Rat :=
  Quotient.mk PreRat.instSetoid (if h:b ≠ 0 then ⟨ a,b,h ⟩ else ⟨ 0, 1, by decide ⟩)

infix:100 " // " => Rat.formalDiv

/-- Definition 4.2.1 (Rationals, equality) -/
theorem Rat.eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0): a // b = c // d ↔ a * d = c * b := by
  simp [formalDiv, hb, hd, Quotient.eq, PreRat.instSetoid]

/-- Definition 4.2.1 (Rationals, existence of a representation) -/
theorem Rat.eq_diff (n:Rat) : ∃ a b, b ≠ 0 ∧ n = a // b := by
  apply Quotient.ind _ n; intro ⟨ a, b, h ⟩
  refine ⟨ a, b, h, ?_ ⟩
  simp [formalDiv, h]

/--
  Decidability of equality. Hint: modify the proof of {lean}`DecidableEq Int` from the previous
  section. However, because formal division handles the case of zero denominator separately, it
  may be more convenient to avoid that operation and work directly with the {name}`Quotient` API.

-/
noncomputable instance Rat.decidableEq : DecidableEq Rat := by
  intro x y
  let ex := eq_diff x
  set hb := ex.choose_spec.choose_spec
  set b := ex.choose_spec.choose
  set a := ex.choose
  let ey := eq_diff y
  set hd := ey.choose_spec.choose_spec
  set d := ey.choose_spec.choose
  set c := ey.choose
  have : Decidable (a // b = c // d) := by
    rw[eq]
    exact decEq _ _
    exact hb.1
    exact hd.1
  simpa only [hb.2,hd.2]

/-- Lemma 4.2.3 (Addition well-defined) -/
instance Rat.add_inst : Add Rat where
  add := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*d+b*c) // (b*d)) (by
    intro ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ⟨ a', b', h1' ⟩ ⟨ c', d', h2' ⟩ h3 h4
    simp_all [Quotient.eq]
    linear_combination d * d' * h3 + b * b' * h4
  )

/-- Definition 4.2.2 (Addition of rationals) -/
theorem Rat.add_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) + (c // d) = (a*d + b*c) // (b*d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/-- Lemma 4.2.3 (Multiplication well-defined) -/
instance Rat.mul_inst : Mul Rat where
  mul := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*c) // (b*d)) (by 
    intro ⟨a1,a2,ha⟩ ⟨b1,b2,hb⟩ ⟨c1,c2,hc⟩ ⟨d1,d2,hd⟩  hac hbd
    simp at hac hbd
    simp only
    have hab : a2 * b2 ≠ 0 := by
      by_contra h
      rw[mul_eq_zero] at h
      tauto
    have hcd : c2 * d2 ≠ 0 := by
      by_contra h
      rw[mul_eq_zero] at h
      tauto

    simp[eq (a1 * b1) (c1 * d1) hab hcd]
    calc
      _ = (a1 * c2) * (b1 * d2) := by ring
      _ = _ := by rw[hac,hbd];ring
  )

/-- Definition 4.2.2 (Multiplication of rationals) -/
theorem Rat.mul_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) * (c // d) = (a*c) // (b*d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/-- Lemma 4.2.3 (Negation well-defined) -/
instance Rat.neg_inst : Neg Rat where
  neg := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ (-a) // b) (by 
    intro ⟨a1,a2,ha⟩ ⟨b1,b2,hb⟩ hab
    simp at hab
    simp only [eq (-a1) (-b1) ha hb]
    simp[hab]
  )

/-- Definition 4.2.2 (Negation of rationals) -/
theorem Rat.neg_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : - (a // b) = (-a) // b := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

/-- Embedding the integers in the rationals -/
instance Rat.instIntCast : IntCast Rat where
  intCast a := a // 1

instance Rat.instNatCast : NatCast Rat where
  natCast n := (n:ℤ) // 1

instance Rat.instOfNat {n:ℕ} : OfNat Rat n where
  ofNat := (n:ℤ) // 1

theorem Rat.coe_Int_eq (a:ℤ) : (a:Rat) = a // 1 := rfl

theorem Rat.coe_Nat_eq (n:ℕ) : (n:Rat) = n // 1 := rfl

theorem Rat.of_Nat_eq (n:ℕ) : (ofNat(n):Rat) = (ofNat(n):Nat) // 1 := rfl

/-- natCast distributes over successor -/
theorem Rat.natCast_succ (n: ℕ) : ((n + 1: ℕ): Rat) = (n: Rat) + 1 := by
  simp_rw[coe_Nat_eq,of_Nat_eq]
  rw[add_eq,eq] <;> simp

/-- intCast distributes over addition -/
lemma Rat.intCast_add (a b:ℤ) : (a:Rat) + (b:Rat) = (a+b:ℤ) := by
  simp_rw[coe_Int_eq]
  rw[add_eq,eq] <;> simp

/-- intCast distributes over multiplication -/
lemma Rat.intCast_mul (a b:ℤ) : (a:Rat) * (b:Rat) = (a*b:ℤ) := by
  simp_rw[coe_Int_eq]
  rw[mul_eq,eq] <;> simp

/-- intCast commutes with negation -/
lemma Rat.intCast_neg (a:ℤ) : - (a:Rat) = (-a:ℤ) := rfl

theorem Rat.coe_Int_inj : Function.Injective (fun n:ℤ ↦ (n:Rat)) := by
  intro z1 z2
  simp
  intro heq
  simp_rw[coe_Int_eq] at heq
  rw[eq] at heq<;> simp_all


/--
  Whereas the book leaves the inverse of 0 undefined, it is more convenient in Lean to assign a
  "junk" value to this inverse; we arbitrarily choose this junk value to be 0.
-/
instance Rat.instInv : Inv Rat where
  inv := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ b // a) (by
    rintro ⟨a1,a2,ha⟩ ⟨b1,b2,hb⟩  heq
    simp at heq; simp only
    by_cases ha1 : a1 ≠ 0 <;>
    by_cases hb1 : b1 ≠ 0
    . 
      rw[eq]
      simpa[mul_comm]  using heq.symm
      assumption'
    .
      push_neg at hb1
      simp[hb1] at heq
      tauto
    .
      push_neg at ha1
      simp[ha1] at heq
      tauto
    push_neg at ha1 hb1
    simp  [formalDiv,ha1,hb1]
)

lemma Rat.inv_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a // b)⁻¹ = b // a := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

@[simp]
theorem Rat.inv_zero : (0:Rat)⁻¹ = 0 := rfl

/-- Proposition 4.2.4 (laws of algebra, additive group) / Exercise 4.2.3 -/
instance Rat.addGroup_inst : AddGroup Rat :=
AddGroup.ofLeftAxioms (by
  -- this proof is written to follow the structure of the original text.
  intro x y z
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
  obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
  have hbd : b*d ≠ 0 := Int.mul_ne_zero hb hd     -- can also use `observe hbd : b*d ≠ 0` here
  have hdf : d*f ≠ 0 := Int.mul_ne_zero hd hf     -- can also use `observe hdf : d*f ≠ 0` here
  have hbdf : b*d*f ≠ 0 := Int.mul_ne_zero hbd hf -- can also use `observe hbdf : b*d*f ≠ 0` here
  rw [add_eq _ _ hb hd, add_eq _ _ hbd hf, add_eq _ _ hd hf,
      add_eq _ _ hb hdf, ←mul_assoc b, eq _ _ hbdf hbdf]
  ring
) (
  by 
  intro a
  obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a 
  simp only [of_Nat_eq]
  rw[add_eq]
  simp
  simp
  assumption
) (
  by 
    intro a
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a 
    rw[of_Nat_eq,neg_eq,add_eq,eq]
    ring
    simpa
    simp
    assumption'
 )

/-- Proposition 4.2.4 (laws of algebra, additive commutative group) / Exercise 4.2.3 -/
instance Rat.instAddCommGroup : AddCommGroup Rat where
  add_comm := by
    intro a b
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    rw[add_eq,add_eq,eq]
    ring
    simp;tauto
    simp;tauto
    assumption'

/-- Proposition 4.2.4 (laws of algebra, commutative monoid) / Exercise 4.2.3 -/
instance Rat.instCommMonoid : CommMonoid Rat where
  mul_comm := by
    intro a b
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    rw[mul_eq,mul_eq,eq]
    ring
    simp;tauto
    simp;tauto
    assumption'
  mul_assoc := by
    intro a b c
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    obtain ⟨c1,c2,hc,rfl⟩ := eq_diff c
    rw[mul_eq,mul_eq,mul_eq,mul_eq,eq]
    . ring
    all_goals
      simp[hc,hb,ha]
  one_mul := by
    intro a
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    rw[of_Nat_eq,mul_eq,eq]
    ring
    all_goals
      simp[ha]
  mul_one := by
    intro a
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    rw[of_Nat_eq,mul_eq,eq]
    ring
    all_goals
      simp[ha]

/-- Proposition 4.2.4 (laws of algebra, commutative ring) / Exercise 4.2.3 -/
instance Rat.instCommRing : CommRing Rat where
  left_distrib := by
    intro a b c
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    obtain ⟨c1,c2,hc,rfl⟩ := eq_diff c
    rw[add_eq,mul_eq,mul_eq,mul_eq,add_eq,eq]
    ring
    all_goals
      simp[ha,hb,hc]
  right_distrib := by
    intro a b c
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    obtain ⟨c1,c2,hc,rfl⟩ := eq_diff c
    rw[add_eq,mul_eq,mul_eq,mul_eq,add_eq,eq]
    ring
    all_goals
      simp[ha,hb,hc]
  zero_mul := by
    intro a
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    rw[of_Nat_eq,mul_eq,eq]
    ring
    all_goals
      simp[ha]
  mul_zero := by
    intro a
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    rw[of_Nat_eq,mul_eq,eq]
    ring
    all_goals
      simp[ha]
  mul_assoc := by 
    intro a b c
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    obtain ⟨c1,c2,hc,rfl⟩ := eq_diff c
    rw[mul_eq,mul_eq,mul_eq,mul_eq,eq]
    ring
    all_goals
      simp[ha,hb,hc]
  -- Usually CommRing will generate a natCast instance and a proof for this.
  -- However, we are using a custom natCast for which `natCast_succ` cannot
  -- be proven automatically by `rfl`. Luckily we have proven it already.
  natCast_succ := natCast_succ

instance Rat.instRatCast : RatCast Rat where
  ratCast q := q.num // q.den

theorem Rat.ratCast_inj : Function.Injective (fun n:ℚ ↦ (n:Rat)) := by
  intro q1 q2 heq
  simp at heq
  set num1 : ℤ := q1.num
  set den1 : ℤ := (q1.den:ℤ)
  have hden1 : den1 ≠ 0 := by simp[den1, q1.den_nz]
  set num2 : ℤ := q2.num
  set den2 : ℤ := (q2.den:ℤ)
  have hden2 : den2 ≠ 0 := by simp[den2, q2.den_nz]
  change num1 // den1 = num2 // den2 at heq
  rw[eq _ _ hden1 hden2] at heq
  qify at heq hden1 hden2
  have hq1 : num1 / den1 = q1 := Rat.num_div_den q1
  have hq2 : num2 / den2 = q2 := Rat.num_div_den q2
  simp[← hq1, ← hq2]
  rwa[div_eq_div_iff hden1 hden2]

theorem Rat.coe_Rat_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a/b:ℚ) = a // b := by
  set q := (a/b:ℚ)
  set num :ℤ := q.num
  set den :ℤ := (q.den:ℤ)
  have hden : den ≠ 0 := by simp [den, q.den_nz]
  change num // den = a // b
  rw [eq _ _ hden hb]
  qify
  have hq : num / den = q := Rat.num_div_den q
  rwa [div_eq_div_iff] at hq <;> simp [hden, hb]

/-- Default definition of division -/
instance Rat.instDivInvMonoid : DivInvMonoid Rat where

theorem Rat.div_eq (q r:Rat) : q/r = q * r⁻¹ := by rfl

/-- Proposition 4.2.4 (laws of algebra, field) / Exercise 4.2.3 -/
instance Rat.instField : Field Rat where
  exists_pair_ne := by
    use 1,2
    by_contra heq
    simp only [of_Nat_eq] at heq
    rw[eq _ _ (by simp) (by simp) ]at heq
    simp at heq
  mul_inv_cancel := by
    intro a ane
    obtain ⟨a1,a2,ha2,rfl⟩  := eq_diff a
    have ha1 : a1 ≠ 0 := by
      contrapose! ane
      rw[of_Nat_eq,eq _ _ ha2 (by simp),ane]
      simp
    rw[inv_eq _ ha2,of_Nat_eq,mul_eq _ _ ha2 ha1,eq _ _ (by simp; tauto) (by simp)]
    ring
  inv_zero := rfl
  ratCast_def := by
    intro q
    set num := q.num
    set den := q.den
    have hden : (den:ℤ) ≠ 0 := by simp [den, q.den_nz]
    rw [← Rat.num_div_den q]
    convert coe_Rat_eq _ hden
    rw [coe_Int_eq, coe_Nat_eq, div_eq, inv_eq, mul_eq, eq] <;> simp [num, den, q.den_nz]
  qsmul := _
  nnqsmul := _

example : (3//4) / (5//6) = 9 // 10 := by
  rw[Rat.div_eq,Rat.inv_eq,Rat.mul_eq,Rat.eq] <;> simp

/-- Definition of subtraction (rationals). -/
theorem Rat.sub_eq (a b:Rat) : a - b = a + (-b) := by rfl

def Rat.coe_int_hom : ℤ →+* Rat where
  toFun n := (n:Rat)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by simp
  map_mul' := by simp

/-- Definition 4.2.6 (positivity) -/
def Rat.isPos (q:Rat) : Prop := ∃ a b:ℤ, a > 0 ∧ b > 0 ∧ q = a/b

/-- Definition 4.2.6 (negativity) -/
def Rat.isNeg (q:Rat) : Prop := ∃ r:Rat, r.isPos ∧ q = -r

theorem Rat.eq_diff' (x : Rat) : ∃ a b : ℤ, b ≠ 0 ∧ x = a/b := by
  obtain ⟨a,b,hx,rfl⟩ := eq_diff x
  use a, b
  simp[hx]
  simp_rw[div_eq,coe_Int_eq]
  rw[
    inv_eq _ (by simp), 
    mul_eq _ _ (by simp) hx,
    eq _ _ hx (by simp[hx])
  ]
  ring

theorem Rat.eq_diff'' (x : Rat) : ∃ a b : ℤ, b ≠ 0 ∧ x = (a/b:ℚ) := by
  obtain ⟨a,b,hx,rfl⟩ := eq_diff x
  use a, b
  refine ⟨hx, ?_⟩  
  rw[coe_Rat_eq _ hx]

theorem Rat.div_eq_formal_div {x y :ℤ} (h: y ≠ 0) : x / y = x // y := by
  simp[coe_Int_eq]
  rw[div_eq,inv_eq _ (by simp),mul_eq _ _ (by simp) h, eq _ _ (by simp[h]) h]
  ring

/-- Lemma 4.2.7 (trichotomy of rationals) / Exercise 4.2.4 -/
theorem Rat.trichotomous (x:Rat) : x = 0 ∨ x.isPos ∨ x.isNeg := by
  obtain ⟨x1, x2, hx,rfl⟩ := eq_diff' x 
  obtain (hx1 | hx1 | hx1) := Int.sign_trichotomy x1 <;>
  obtain (hx2 | hx2 | hx2) := Int.sign_trichotomy x2 <;>
  simp at hx1 hx2 <;> try contradiction
  .
    right;left;simp[isPos]
    use x1; simp[hx1]
    use x2
  . right; right
    simp[isNeg]
    use x1/(-x2)
    refine ⟨?_, by ring⟩ 
    simp[isPos]
    use x1; simp[hx1]
    use -x2; simp[hx2]
  . left; simp[hx1]
  . left; simp[hx1]
  . right;right
    use (-x1)/x2
    refine ⟨?_, by ring⟩ 
    use -x1,x2
    simp[hx1,hx2]
  . right;left
    use -x1, -x2
    simp[hx1,hx2]

/-- Lemma 4.2.7 (trichotomy of rationals) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_pos (x:Rat) : ¬(x = 0 ∧ x.isPos) := by
  by_contra h 
  obtain ⟨hz, hpos⟩ := h 
  obtain ⟨a,b,ha,hb,hxab⟩ := hpos  
  simp[hz] at hxab
  rw[div_eq] at hxab
  simp at hxab
  obtain (hx| hx) := hxab 
  <;> simp only[coe_Int_eq,of_Nat_eq] at hx
  <;> rw[eq _ _ (by simp) (by simp)] at hx
  <;>omega

/-- Lemma 4.2.7 (trichotomy of rationals) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_neg (x:Rat) : ¬(x = 0 ∧ x.isNeg) := by
  by_contra h 
  obtain ⟨hz, hneg⟩ := h 
  obtain ⟨hap, ⟨  a,b,ha,hb,hxab ⟩,hxneg⟩ := hneg
  simp[hxab] at hxneg
  rw[hz] at hxneg
  simp at hxneg
  obtain (hx| hx) := hxneg
  <;> simp only[coe_Int_eq,of_Nat_eq] at hx
  <;> rw[eq _ _ (by simp) (by simp)] at hx
  <;>omega

/-- Lemma 4.2.7 (trichotomy of rationals) / Exercise 4.2.4 -/
theorem Rat.not_pos_and_neg (x:Rat) : ¬(x.isPos ∧ x.isNeg) := by
  by_contra h
  obtain ⟨hpos,hneg⟩:=h 
  obtain ⟨pa,pb,hpa,hpb,hpxab⟩  := hpos
  obtain ⟨hnegv, ⟨na,nb,hna,hnb,hnxab⟩,hxneg ⟩ := hneg
  rw[hnxab,hpxab,div_eq_formal_div (by omega), div_eq_formal_div (by omega),neg_eq _ (by omega),eq _ _ (by omega) (by omega)] at hxneg
  have hpab :=  mul_pos hpa hnb 
  have hnab := mul_pos hna hpb
  rw[hxneg] at hpab
  simp at hpab 
  omega

/-- Definition 4.2.8 (Ordering of the rationals, strict) -/
instance Rat.instLT : LT Rat where
  lt x y := (x-y).isNeg

/-- Definition 4.2.8 (Ordering of the rationals, non-strict) -/
instance Rat.instLE : LE Rat where
  le x y := (x < y) ∨ (x = y)

theorem Rat.lt_iff (x y:Rat) : x < y ↔ (x-y).isNeg := by rfl
theorem Rat.le_iff (x y:Rat) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl
theorem Rat.neg_sub (x y: Rat) : x - y = - (y - x) := by ring
theorem Rat.gt_iff (x y:Rat) : x > y ↔ (x-y).isPos := by
  have dif := lt_iff y x
  simp[dif]
  constructor
  . intro h
    choose v hv hvyx using h
    have : - (-v) = x - y := by
      rw[← hvyx]; ring
    simp at this
    rwa[this] at hv
  intro h
  set v := y - x with hv
  have : -v = x - y := by simp[hv]
  rw[← this] at h
  use -v
  simp[h]
theorem Rat.ge_iff (x y:Rat) : x ≥ y ↔ (x > y) ∨ (x = y) := by
  have le := le_iff y x;tauto

/-- Proposition 4.2.9(a) (order trichotomy) / Exercise 4.2.5 -/
theorem Rat.trichotomous' (x y:Rat) : x > y ∨ x < y ∨ x = y := by
  set v := x - y with dv
  obtain (hv|hv|hv) := trichotomous v
  . right;right
    rw[hv] at dv
    symm at dv
    apply_fun fun exp ↦  exp + y at dv
    simpa using dv
  . left
    rw[gt_iff]
    simpa
  right;left
  rw[lt_iff];simpa

/-- Proposition 4.2.9(a) (order trichotomy) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_lt (x y:Rat) : ¬ (x > y ∧ x < y):= by
  rw[lt_iff,gt_iff]
  set v:= x-y
  convert not_pos_and_neg v

/-- Proposition 4.2.9(a) (order trichotomy) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_eq (x y:Rat) : ¬ (x > y ∧ x = y):= by 
  by_contra h
  obtain ⟨hp,hz⟩ := h 
  rw[gt_iff] at hp
  apply_fun fun exp ↦ exp - y at hz
  simp at hz
  have hv := not_zero_and_pos (x - y)
  tauto


/-- Proposition 4.2.9(a) (order trichotomy) / Exercise 4.2.5 -/
theorem Rat.not_lt_and_eq (x y:Rat) : ¬ (x < y ∧ x = y):= by
  by_contra h
  obtain ⟨hn,hz⟩ := h 
  rw[lt_iff] at hn
  apply_fun fun exp ↦ exp - y at hz
  simp at hz
  have hv := not_zero_and_neg (x - y)
  tauto

/-- Proposition 4.2.9(b) (order is anti-symmetric) / Exercise 4.2.5 -/
theorem Rat.antisymm (x y:Rat) : x < y ↔ y > x := by
  have h := lt_iff x y
  simp[h]

/-- Proposition 4.2.9(c) (order is transitive) / Exercise 4.2.5 -/
theorem Rat.lt_trans {x y z:Rat} (hxy: x < y) (hyz: y < z) : x < z := by
  rw[lt_iff] at *
  set v1 := x - y with hv1
  choose nv1 hnv1 heq1 using hxy
  set v2 := y - z with hv2
  choose nv2 hnv2 heq2 using hyz
  have : x - z = v1 + v2 := by simp[hv1,hv2]
  rw[this]
  use nv1 + nv2
  simp[heq1,heq2]
  choose a1 b1 ha1 hb1 hab1 using hnv1
  choose a2 b2 ha2 hb2 hab2 using hnv2
  refine ⟨?_,by ring⟩ 
  rw[div_eq_formal_div (by omega)] at hab1
  rw[div_eq_formal_div (by omega)] at hab2
  rw[hab1,hab2,add_eq]
  use a1*b2+b1*a2, b1*b2
  split_ands
  . 
    have  := mul_pos ha1 hb2
    have := mul_pos hb1 ha2
    omega
  . apply mul_pos hb1 hb2
  . 
    have := mul_pos hb1 hb2
    rw[div_eq_formal_div (by omega)]
  omega
  omega

/-- Proposition 4.2.9(d) (addition preserves order) / Exercise 4.2.5 -/
theorem Rat.add_lt_add_right {x y:Rat} (z:Rat) (hxy: x < y) : x + z < y + z := by
  rw[lt_iff] at *
  simpa

/-- Proposition 4.2.9(e) (positive multiplication preserves order) / Exercise 4.2.5 -/
theorem Rat.mul_lt_mul_right {x y z:Rat} (hxy: x < y) (hz: z.isPos) : x * z < y * z := by
  rw[lt_iff] at *
  have : ((x-y)*z).isNeg := by
    choose v hv hvxy using hxy
    use v*z
    refine ⟨?_, by simp[hvxy]⟩ 
    choose za zb hza hzb hzab using hz
    choose va vb hva hvb hvab using hv
    rw[hvab,hzab,div_eq_formal_div (by omega),div_eq_formal_div (by omega), mul_eq _ _ (by omega) (by omega)]
    use va * za, vb * zb
    split_ands
    . exact mul_pos hva hza
    . exact mul_pos hvb hzb
    have := mul_pos hvb hzb
    rw[div_eq_formal_div (by omega)]
  ring_nf at this
  assumption

/-- (Not from textbook) Establish the decidability of this order. -/
instance Rat.decidableRel : DecidableRel (· ≤ · : Rat → Rat → Prop) := by
  intro n m
  have : ∀ (n:PreRat) (m: PreRat),
      Decidable (Quotient.mk PreRat.instSetoid n ≤ Quotient.mk PreRat.instSetoid m) := by
    intro ⟨ a,b,hb ⟩ ⟨ c,d,hd ⟩
    -- at this point, the goal is morally `Decidable(a//b ≤ c//d)`, but there are technical
    -- issues due to the junk value of formal division when the denominator vanishes.
    -- It may be more convenient to avoid formal division and work directly with `Quotient.mk`.
    cases (0:ℤ).decLe (b*d) with
      | isTrue hbd =>
        cases (a * d).decLe (c * b) with
          | isTrue h =>
            apply isTrue
            rw[le_iff]
            by_cases heq : a * d = c * b
            . 
              right
              rw[← PreRat.eq (hb := hb) (hd := hd) ] at heq
              exact Quotient.sound heq
            . 
              left
              have hbd' : 0 ≠ b * d := by
                simp;tauto
              have hlt : a * d < c * b := by omega
              simp[lt_iff]
              set x: PreRat := ⟨a,b,hb⟩ 
              set y: PreRat := ⟨c,d,hd⟩ 
              set xr : Rat := ⟦x⟧ 
              set yr : Rat := ⟦y⟧ 
              use yr  + (- xr)
              split_ands
              use c * b - a * d, b*d
              split_ands
              . omega
              . omega
              have : xr = a // b := by
                unfold Rat.formalDiv 
                simp[xr,x,hb]
              rw[this]
              have : yr = c // d := by
                unfold Rat.formalDiv 
                simp[yr,hd,y] 
              rw[this]
              rw[neg_eq,add_eq,div_eq_formal_div,eq]
              ring
              all_goals
                simp;tauto
          | isFalse h =>
            apply isFalse
            push_neg at h
            have hbd' : 0 ≠ b * d := by
              simp;tauto
            have hbd'' : 0 < b * d := by
              omega
            set x : Rat := ⟦⟨a,b,hb⟩⟧   
            set y : Rat := ⟦⟨c,d,hd⟩⟧   
            simp only [le_iff, lt_iff]
            suffices h: (x+ (-y)).isPos from by
              push_neg
              split_ands
              . have npn := not_pos_and_neg (x-y)
                tauto
              have npz := not_zero_and_pos (x-y) 
              apply_fun fun exp ↦ exp - y
              simp;tauto

            have :y = c // d := by unfold Rat.formalDiv; simp[y,hd]
            rw[this]
            have :x = a // b := by unfold Rat.formalDiv;simp[x,hb]
            rw[this]
            rw[
              neg_eq _ hd,
              add_eq _ _ hb hd,
              ]
            use (a * d + b * -c) , (b * d)
            split_ands
            . calc
                _ > (c * b) + (b * -c) := by simp[h]
                _ = _ := by ring
            simpa
            rw[div_eq_formal_div hbd'.symm]
      | isFalse hbd =>
        cases (b * c).decLe (a * d) with
          | isTrue h =>
            apply isTrue
            push_neg at hbd
            set x : Rat := ⟦⟨a,b,hb⟩⟧   
            set y : Rat := ⟦⟨c,d,hd⟩⟧   
            rw[le_iff,lt_iff]
            suffices hsuf : ¬ (x-y).isPos from by
              have tri := trichotomous (x - y)
              simp[hsuf] at tri
              obtain (eq | neg) := tri
              . right
                rwa[sub_eq_zero] at eq
              left; assumption
            by_contra hcon
            obtain ⟨ca, cb, hca, hcb, hcabv⟩ := hcon 
            rw[sub_eq_add_neg] at hcabv
            have :y = c // d := by unfold Rat.formalDiv;simp[y,hd]
            rw[this] at hcabv
            have :x = a // b := by unfold Rat.formalDiv;simp[x,hb]
            rw[this] at hcabv
            rw[
              neg_eq _ hd,
              add_eq _ _ hb hd,
              div_eq_formal_div (by omega),
              eq _ _ (by simp; tauto) (by omega)
            ] at hcabv
            have hneg : ca * (b * d) < 0 := by
              apply mul_neg_of_pos_of_neg hca hbd
            have hpos' : (a * d + b * -c) ≥ 0 := by
              calc
                _ ≥ (b * c + b * -c) := by simp[h]
                _ = _ := by simp
            have hpos : (a * d + b * -c) * cb ≥ 0 := by
              apply mul_nonneg hpos' (by omega)
            rw[hcabv] at hpos
            omega
          | isFalse h =>
            apply isFalse
            push_neg at hbd
            push_neg at h
            set x : Rat := ⟦⟨a,b,hb⟩⟧   
            set y : Rat := ⟦⟨c,d,hd⟩⟧   
            rw[le_iff,lt_iff]
            suffices h: (x+ (-y)).isPos from by
              push_neg
              split_ands
              . have npn := not_pos_and_neg (x-y)
                tauto
              have npz := not_zero_and_pos (x-y) 
              apply_fun fun exp ↦ exp - y
              simp;tauto
            have :y = c // d := by unfold Rat.formalDiv;simp[y,hd]
            rw[this] 
            have :x = a // b := by unfold Rat.formalDiv;simp[x,hb]
            rw[this] 
            rw[
              neg_eq _ hd,
              add_eq _ _ (by omega) hd
              ]
            use a * -d + b * c , b * -d
            split_ands
            rw[mul_neg]
            simp
            . exact h
            simpa
            rw[div_eq_formal_div (by simp;tauto),
              eq _ _ (by simp;tauto) (by simp;tauto)]
            ring
  exact Quotient.recOnSubsingleton₂ n m this

/-- (Not from textbook) Rat has the structure of a linear ordering. -/
instance Rat.instLinearOrder : LinearOrder Rat where
  le_refl := by
    intro a; right;rfl
  le_trans := by
    intro a b c hab hbc
    rw[le_iff] at *
    obtain (hablt | habeq ):= hab <;>
    obtain (hbclt | hbceq ):= hbc
    . left; apply lt_trans hablt hbclt
    all_goals
      simp_all
  lt_iff_le_not_ge := by
    intro a b
    simp[le_iff]
    suffices heq : a < b ↔ a < b ∧ ¬b < a ∧ ¬ b = a from by
      rw[heq]; simp
      intro nle neq 
      simp[nle,neq]
      intro eq; symm at eq
      contradiction
    simp
    intro le
    have hne := not_lt_and_eq a b
    have hngt := not_gt_and_lt a b
    tauto
  le_antisymm := by
    intro a b hle hge
    rw[le_iff] at hle hge
    have hne := not_lt_and_eq a b
    have hngt := not_gt_and_lt a b
    have hnb := not_gt_and_eq a b
    obtain (hlt | heq ) := hle <;>
    obtain (hgt | heq2 ):= hge <;>
    tauto
  le_total := by
    intro a b
    by_cases hle : a ≤ b ; tauto
    right
    rw[le_iff] at *
    left
    have tri := trichotomous' a b
    tauto
  toDecidableLE := decidableRel
lemma Rat.isPos_iff_gt_0 {a : Rat} : a.isPos ↔ a > 0:= by
  rw[gt_iff];simp
lemma Rat.isNeg_iff_lt_0 {a : Rat} : a.isNeg ↔ a < 0:= by
  rw[lt_iff];simp
/-- (Not from textbook) Rat has the structure of a strict ordered ring. -/
instance Rat.instIsStrictOrderedRing : IsStrictOrderedRing Rat where
  add_le_add_left := by
    intro a b le
    intro c
    rw[le_iff] at *
    obtain (hlt | heq) := le
    . 
      obtain ⟨v,hv,habv⟩:= hlt 
      left
      use v
      simp[hv,habv]
    right;simp[heq]
  add_le_add_right := by
    intro a b le c
    rw[le_iff] at *
    obtain (hlt | heq) := le
    . 
      obtain ⟨v,hv,habv⟩:= hlt 
      left
      use v
      simp[hv,habv]
    right;simp[heq]
  mul_lt_mul_of_pos_left := by
      
    intro c hc a b lt 
    have hc := (isPos_iff_gt_0).mpr hc
    have con:= mul_lt_mul_right lt hc 
    simpa[ mul_comm] using con
  mul_lt_mul_of_pos_right := by
    intro c hc a b hab 
    have hc := (isPos_iff_gt_0).mpr hc
    exact mul_lt_mul_right hab hc 
  le_of_add_le_add_left := by
    intro a b c le
    rw[le_iff]
    obtain ⟨v,hv,hvab⟩ | eq:= le 
    simp at hvab; left; use v
    right;simpa using eq
  zero_le_one := by
    rw[le_iff]
    left
    use 1
    simp
    use 1,1
    simp
/-- Exercise 4.2.6 -/
theorem Rat.mul_lt_mul_right_of_neg (x y z:Rat) (hxy: x < y) (hz: z.isNeg) : x * z > y * z := by
    rw[isNeg_iff_lt_0] at hz
    simpa[_root_.mul_lt_mul_right_of_neg hz]

/--
  Not in textbook: create an equivalence between Rat and ℚ. This requires some familiarity with
  the API for Mathlib's version of the rationals.
-/
abbrev Rat.equivRat : Rat ≃ ℚ where
  toFun := Quotient.lift (fun ⟨ a, b, h ⟩ ↦ a / b) (by
    intro a b hab
    rw[PreRat.eq] at hab
    have ha := a.nonzero
    have hb := b.nonzero
    qify at hab ha hb
    simp
    set aa := (a.numerator : ℚ)
    set ab := (a.denominator : ℚ)
    set ba := (b.numerator : ℚ )
    set bb := (b.denominator : ℚ)
    exact (div_eq_div_iff ha hb).mpr hab
  )
  invFun := fun n: ℚ ↦ (n:Rat)
  left_inv n := by
    obtain ⟨a,b,hab,rfl⟩ := eq_diff n 
    simp[hab]
    rw[div_eq_formal_div hab]
  right_inv n := by
    set a := n.num
    set hb := n.den_ne_zero
    set b  := (n.den : ℤ )
    have : n = (a / b) := by
      simp[a,b]
      rw[Rat.num_div_den]
    have hb : b ≠ 0 := by simp[b]
    have eq := coe_Rat_eq a hb
    simp[← this] at eq
    simp[eq,hb]
    exact this.symm

/-- Not in textbook: equivalence preserves order -/
abbrev Rat.equivRat_order : Rat ≃o ℚ where
  toEquiv := equivRat
  map_rel_iff' := by
    intro a b
    set aq := equivRat a
    have : a = equivRat.symm aq := by simp only[aq,Equiv.symm_apply_apply] 
    rw[this]
    set bq := equivRat b
    have : b = equivRat.symm bq := by simp only[bq,Equiv.symm_apply_apply] 
    rw[this]
    simp

/-- Not in textbook: equivalence preserves ring operations -/
abbrev Rat.equivRat_ring : Rat ≃+* ℚ where
  toEquiv := equivRat
  map_add' := by
    intro a b
    rw[Equiv.toFun_as_coe]
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    rw[add_eq _ _ ha hb]
    simp[ha,hb]
    field_simp

  map_mul' := by 
    intro a b
    rw[Equiv.toFun_as_coe]
    obtain ⟨a1,a2,ha,rfl⟩ := eq_diff a
    obtain ⟨b1,b2,hb,rfl⟩ := eq_diff b
    rw[ mul_eq _ _ ha hb] 
    simp[ha,hb]
    field_simp

/--
  (Not from textbook) The textbook rationals are isomorphic (as a field) to the Mathlib rationals.
-/
def Rat.equivRat_ring_symm : ℚ ≃+* Rat := Rat.equivRat_ring.symm

end Section_4_2
