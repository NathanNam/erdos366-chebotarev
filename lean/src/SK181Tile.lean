import SK177Apply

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- A single admissible approximation, keeping the exact ten conditions from tiles177. -/
def tile181 (ε : ℝ) (B : Test E (first d a).env) {J : Type} [Fintype J]
    (W : J → Win E (first d a).env) (I : J → Band) (H V : J → ℝ)
    (D : Finset (FinPlace E)) : Prop :=
  let r := first d a
  let Q := b.pr ∪ large d a
  let F := fibres177 E Q
  let T := B + r.markers + ∑ j, Test.win (W j) (I j) (H j)
  let T' := B + r.markers + ∑ j, Test.win (W j) (I j)
    (H j + max (a.κ₀ * V j / (I j).lo) (a.κ₀ * V j / (I j).hi))
  B.Taps ∧ (∀ j, (W j).tau = 0) ∧
  (∀ j (φ : E →+* ℂ) (x : r.Ω),
    ‖φ (((W j).x x : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) ∧
  Disjoint F D ∧ T.Covered (F ∪ D) ∧
  sys.C.cost (plain d b t U a l) - sys.C.cost T ≤ ε ∧
  sys.C.cost T' ≤ sys.C.cost (lower d b t U a l) + ε ∧
  (∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo) ≤ ε ∧
  (∀ p ∈ Q, ∀ v : PPlace E p.val, (sys.W v.val a.κ₀).cost T ≤
    (sys.W v.val a.κ₀).cost (changed d b t U a l p v)) ∧
  (∑ v ∈ D, v.place.weight * ((sys.W v a.κ₀).cost T - sys.C.cost T)) ≤ ε

theorem tileExact181 :
    tiles177 d b t U a l sys ↔
    ∀ ε : ℝ, 0 < ε →
    ∃ (B : Test E (first d a).env) (J : Type) (inst : Fintype J)
      (W : J → Win E (first d a).env) (I : J → Band) (H V : J → ℝ)
      (D : Finset (FinPlace E)),
      letI := inst
      tile181 d b t U a l sys ε B W I H V D := Iff.rfl

/-- The only remaining price call. Arbitrarily fine accuracy at fixed G
and prefix, only over the prescribed fibres, only for admissible tests,
and only if the ordinary product formula is too expensive. -/
def needed181 : Prop :=
  let r := first d a
  let F := fibres177 E (b.pr ∪ large d a)
  ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε ≤ c ∧
  ∀ (B : Test E r.env) (J : Type) [Fintype J] (W : J → Win E r.env)
    (I : J → Band) (H V : J → ℝ) (D : Finset (FinPlace E)),
    tile181 d b t U a l sys ε B W I H V D →
    let R := ∑ j, Test.win (W j) (I j) (H j)
    let T := B + r.markers + R
    let T' := B + r.markers + ∑ j, Test.win (W j) (I j)
      (H j + max (a.κ₀ * V j / (I j).lo) (a.κ₀ * V j / (I j).hi))
    let cap := sys.C.cost T' - sys.C.cost T + normalizer r * archFee d a
    cap + c < sys.C.cost (B + r.markers + R.discount a.κ₀) - sys.C.cost T +
        (a.κ₀ * r.markers.fee + a.κ₀ * R.fee) →
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v a.κ₀).cost T) ≤
        cap + 2*c

omit [IsGalois ℚ E] in
theorem fibresOnly181 {κ : ℝ} (T : Test E (first d a).env)
    (F D : Finset (FinPlace E)) (hd : Disjoint F D) {c cap : ℝ}
    (hex : (∑ v ∈ D, v.place.weight * ((sys.W v κ).cost T - sys.C.cost T)) ≤ c)
    (hp : (∑ v ∈ F ∪ D, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T)) ≤
      cap + c) :
    (∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T)) ≤ cap + 2*c := by
  rw [Finset.sum_union hd] at hp
  have hD : -(∑ v ∈ D, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T)) ≤ c := by
    rw [← Finset.sum_neg_distrib]
    simp only [← mul_neg, neg_sub]
    exact hex
  linarith only [hp,hD]

theorem narrow181 (hg : groupedAt175 d a sys) : needed181 d b t U a l sys := by
  intro c hc
  refine ⟨c,hc,le_rfl,?_⟩
  intro B J inst W I H V D htile
  obtain ⟨hB,hτ,hV,hd,hc',_,_,hfee,_,hex⟩ := htile
  intro R T T' cap _
  exact fibresOnly181 d a sys T _ _ hd hex
    ((hg B hB J W I H V hτ hV _ hc').trans (by
      rw [← add_assoc]
      exact add_le_add le_rfl hfee))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tile181
#print axioms Erdos366.Skeleton.Neutral.tileExact181
#print axioms Erdos366.Skeleton.Neutral.needed181
#print axioms Erdos366.Skeleton.Neutral.fibresOnly181
#print axioms Erdos366.Skeleton.Neutral.narrow181
