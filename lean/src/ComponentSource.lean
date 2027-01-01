import ScanSlack

/-! The open section 9 hypothesis concerns individual marks.
Choose one extension and one positive even degree for all 24 marks.
This route does not import the explicit finite schedule. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

open Polynomial in
def enlarged (A : ℤ) (M : ℕ) : Polynomial ℚ :=
  coverQ A * (X^M-1)

open Polynomial in
theorem common_field (A : ℤ) (M : ℕ) (hm : 0 < M) (R : Idx → ℂ)
    (hR : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) (ζ : ℂ) (hζ : ζ^2+ζ+1=0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (_ : IsGalois ℚ E) (e : E →ₐ[ℚ] ℂ) (Z : E) (U : Idx → E),
      IsSplittingField ℚ E (enlarged A M) ∧ e Z = ζ ∧ ∀ i, e (U i) = R i := by
  classical
  let P := coverPoly A
  let Q := enlarged A M
  have hn : Q ≠ 0 := by
    unfold Q enlarged coverQ
    refine mul_ne_zero (mul_ne_zero (mappedPoly_ne P R hR) ?_) ?_
    · intro h
      have h0 := congrArg (eval (0:ℚ)) h
      norm_num at h0
    intro h
    have h0 := congrArg (eval (0:ℚ)) h
    simp [zero_pow hm.ne'] at h0
  let E := Q.SplittingField
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  let e : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hG : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have lift (x : ℂ) (h : aeval x Q = 0) : ∃ y : E, e y = x := by
    change x ∈ e.range
    rw [← IsSplittingField.adjoin_rootSet_eq_range E Q e]
    exact Algebra.subset_adjoin (mem_rootSet.mpr ⟨hn,h⟩)
  obtain ⟨Z,hZ⟩ := lift ζ (by simp [Q,enlarged,coverQ,hζ])
  have isRoot (i : Idx) : aeval (R i) Q = 0 := by
    have h : aeval (R i) (coverPoly A) = 0 := by
      change Read366.evalInt (R i) P = 0
      rw [hR]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [Q,enlarged,coverQ,map_mul,aeval_map_algebraMap,h,zero_mul]
  choose U hU using fun i => lift _ (isRoot i)
  exact ⟨E,inferInstance,inferInstance,hG,e,Z,U,show IsSplittingField ℚ E Q from inferInstance,hZ,hU⟩

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
def Small (x y : E) (n : ℕ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (d : Presentation x y P S L n), d.Regular ∧
    errors d.data x y n ≤ 0.025 * (Module.finrank ℚ E * Orders.J n)

/-- One-mark version of section 9 with the auxiliary prime chosen first.
The estimate concerns the sum of four errors on an actual presentation. -/
def PerMark (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n → Small (1-u) (Z-Z^2*u) n

/-- One common degree suffices. There is no bound on the auxiliary mesh. -/
def Assembly (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
        (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F),
          e Z = ζ ∧ (∀ i, e (U i) = R i) ∧
          ∃ n : ℕ, 0 < n ∧ Even n ∧ ∀ i, Small (1-U i) (Z-Z^2*U i) n

theorem assemble {A : ℤ} (h : PerMark A) : Assembly A := by
  intro R hR ζ hz hn
  choose m hm using h R hR ζ hz hn
  obtain ⟨M,hM,hprime⟩ := Nat.exists_infinite_primes (univ.sup m)
  obtain ⟨F,k,f,g,e,Z,U,hF,hZ,hU⟩ := common_field A M hprime.pos R hR ζ hz
  have enough (i : Idx) := hm i M ((le_sup (f:=m) (mem_univ i)).trans hM)
    hprime F e Z (U i) hF hZ (hU i)
  choose t ht using enough
  let b := univ.sup t + 1
  have hb : 0 < b+b := by unfold b; omega
  have he : Even (b+b) := ⟨b,rfl⟩
  refine ⟨F,k,f,g,e,Z,U,hZ,hU,b+b,hb,he,fun i => ht i _ ?_ hb he⟩
  have hi : t i ≤ univ.sup t := le_sup (f:=t) (mem_univ i)
  unfold b
  omega

theorem sufficient (n : ℕ) (hn : 0 < n) :
    0.025 ≤ degreeBudget 0.0514157 n := by
  linarith only [degree_budget_gt 0.0514157 n hn]

theorem small_packet {x y : E} {n : ℕ} (hn : 0 < n) (he : Even n)
    (h : Small x y n) : HasDegreePacket x y 0.0514157 := by
  obtain ⟨P,S,L,p,s,l,d,hr,hb⟩ := h
  refine ⟨n,hn,he,P,S,L,p,s,l,d,hr,?_⟩
  exact hb.trans (mul_le_mul_of_nonneg_right (sufficient n hn)
    (by unfold Orders.J; positivity))

theorem cover {A : ℤ} (h : Assembly A) : DegreeCover A 0.0514157 := by
  intro R hR ζ hz hn
  obtain ⟨F,k,f,g,e,Z,U,hZ,hU,n,hp,he,hs⟩ := h R hR ζ hz hn
  refine ⟨F,k,f,g,e,Z,U,hZ,hU,fun _ => 0.0514157,fun _ => by norm_num,?_,?_⟩
  · norm_num [Idx]
  · exact fun i => small_packet hp he (hs i)

theorem original (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → Assembly (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  degree_uniform_solution hc (fun a low high => cover (ha a low high)) scan

theorem from_source (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → PerMark (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  original hc (fun a lo hi => assemble (hp a lo hi)) scan

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.common_field
#print axioms Global366.SlotEnergy.Component.assemble
#print axioms Global366.SlotEnergy.Component.original
#print axioms Global366.SlotEnergy.Component.from_source
