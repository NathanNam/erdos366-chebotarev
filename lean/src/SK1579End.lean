import SK1579Box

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Real Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {k e : ℕ} (B : Board L E G k e) (t : Fin (lengthOf B) → ℝ)
  (picks : Picks G) {C : ℝ}
open Erdos366.Columns OAI.NumberTheory.Beal.Profile
variable {K : Type} [Fintype K] (M : K → Rows d) (j : K → Fin (Count d))
  (a : K → Fin G) (v : K → Fin (G^2)) (hc : 1 ≤ C) (cap : Caps B C) {κ : ℝ} (hκ : 0 < κ)

omit [IsGalois ℚ E] [Fintype K] in
theorem localDisjoint1579 (ha : Function.Injective a) :
    let U := physical1579 d B t a v hc cap hκ
    ∀ i l, i ≠ l → location1579 d B a v i = location1579 d B a v l →
      Disjoint (U i : Set ℝ) (U l : Set ℝ) := by
  intro U
  rintro (i|i) (l|l) hn he
  · change candidate _ (a i.1) (v i.1) = candidate _ (a l.1) (v l.1) at he
    exact same1568 d _ (pos1579 d B t a v hκ) (fun e => hn (congrArg Sum.inl e))
      (ha (candidate_injective _ he).1)
  · exact (extraOther1577 B (a i.1) (v i.1) l he).elim
  · exact (extraOther1577 B (a l.1) (v l.1) i he.symm).elim
  · exact (hn (congrArg Sum.inr (extraUnique1577 B he))).elim

omit [IsGalois ℚ E] in
theorem separated1579 (ha : Function.Injective a) (hw : 2 * span1518 d ≤ (G:ℝ))
    {p : ℝ} (hp : 0 < p) (hs : Injects G (log p) t) :
    let R := tests1569 d M j (extraAut1577 B)
    let U := physical1579 d B t a v hc cap hκ
    (∀ g, ∀ i ∈ R g, ∀ l ∈ R g, i ≠ l → Disjoint (U i : Set ℝ) (U l : Set ℝ)) ∧
    (∀ g, ∃ Y : Set ℝ, IsBand Y ∧ SimpleBand p Y ∧ ∀ i ∈ R g, (U i : Set ℝ) ⊆ Y) := by
  intro R U
  have h := box1579 d B t a v hc cap hκ hw
  exact ⟨fun g => separated1565 (R g) U (location1579 d B a v) hp hs (c:=log κ)
     (fun i _ => h i) (fun i _ l _ => localDisjoint1579 d B t a v hc cap hκ ha i l),
    fun g => windows1565 (R g) U (location1579 d B a v) hp hs (c:=log κ) (fun i _ => h i)⟩

omit [IsGalois ℚ E] [Fintype L] in
theorem invariant1579 :
    (∑ i, (auxiliary1579 B t hc cap hκ i).len) = fillers1575 B := by
  simp only [auxiliary1579,Band.len_scale]
  exact extraBill1577 B t hc cap

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localDisjoint1579
#print axioms Erdos366.Skeleton.Neutral.separated1579
#print axioms Erdos366.Skeleton.Neutral.invariant1579
