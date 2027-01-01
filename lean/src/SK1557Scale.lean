import SK1557Data

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)

omit [IsGalois ℚ E] in
theorem oneScale1557 (D : ℝ) (b : Padded d → ℝ) (c : Alphabet d) :
    0 < factors b D c ∧
    Real.log (factors b D c) = (if c ∈ zone1497 d then -D else 0) +
      Sum.elim b (fun _ => 0) c := by
  rcases c with u|v|w
  · have h : Sum.inl u ∉ zone1497 d := by
      intro ht
      obtain ⟨x,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr x) = (Sum.inl u : Alphabet d) at eq
      cases eq
    exact ⟨Real.exp_pos _,by simp [factors,h]⟩
  · have h : Sum.inr (Sum.inl v) ∉ zone1497 d := by
      intro ht
      obtain ⟨x,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr x) = (Sum.inr (Sum.inl v) : Alphabet d) at eq
      cases eq
    simp [factors,h]
  · have h : Sum.inr (Sum.inr w) ∈ zone1497 d :=
      Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩
    exact ⟨Real.exp_pos _,by simp [factors,h]⟩

omit [IsGalois ℚ E] in
theorem posScale1557 (x : Fin q.p.A × Alphabet d) : 0 < scale1557 d p₀ t q F x := by
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos ?_)
  rintro (r|⟨⟩) _
  · exact (oneScale1557 d (reserveDepth d p₀ G)
      (if r.val < t.length then scaledMass d else 0) (q.word x.1 r)).1
  · exact (oneScale1557 d (reserveDepth d p₀ G) (scaledMass d) x.2).1

omit [IsGalois ℚ E] in
theorem logScale1557 (x : Fin q.p.A × Alphabet d) :
    Real.log (scale1557 d p₀ t q F x) =
      q.p.width x.1 + (if x.2 ∈ zone1497 d then -reserveDepth d p₀ G else 0) + (F-W) +
        ((∑ r : Fin (G-1), if r.val < t.length then activeMass1557 d (q.word x.1 r) else 0) +
          activeMass1557 d x.2) := by
  let D := reserveDepth d p₀ G
  let A := fun r : Fin (G-1) =>
    factors (if r.val < t.length then scaledMass d else 0) D (q.word x.1 r)
  have he : scale1557 d p₀ t q F x =
      Real.exp F * ((∏ r, A r) * factors (scaledMass d) D x.2) := by
    unfold scale1557 slots1557
    rw [Fintype.prod_sum_type,Fintype.prod_unique (fun _ : Unit => _)]
    rfl
  have ha (r) : 0 < A r := (oneScale1557 d D _ _).1
  have hr (r : Fin (G-1)) : Real.log (A r) =
      (if q.word x.1 r ∈ zone1497 d then -D else 0) +
      (if r.val < t.length then activeMass1557 d (q.word x.1 r) else 0) := by
    rw [show Real.log (A r) = _ from (oneScale1557 d D
      (if r.val < t.length then scaledMass d else 0) (q.word x.1 r)).2]
    by_cases h : r.val < t.length
    · rw [ite_eq_left h,ite_eq_left h]
      rfl
    · rw [ite_eq_right h,ite_eq_right h]
      cases q.word x.1 r <;> rfl
  have hp := oneScale1557 d D (scaledMass d) x.2
  have hu := Finset.prod_pos (s:=Finset.univ) fun r _ => ha r
  rw [he,Real.log_mul (Real.exp_pos _).ne' (mul_pos hu hp.1).ne',Real.log_exp,
    Real.log_mul hu.ne' hp.1.ne',Real.log_prod (fun r _ => (ha r).ne'),hp.2,q.width]
  simp only [hr,Finset.sum_add_distrib,activeMass1557,D]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oneScale1557
#print axioms Erdos366.Skeleton.Neutral.posScale1557
#print axioms Erdos366.Skeleton.Neutral.logScale1557
