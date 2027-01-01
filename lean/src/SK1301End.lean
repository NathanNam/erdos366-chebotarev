import SK1300End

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


open Gauss Real Finset PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 2300000
set_option maxRecDepth 64000
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (hr : ∀ a i k x, IsIntegral ℤ (r a i k x))
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ j, ι j → ℝ)
    (V : View Plane X) (hV : V.Separates) (site : J → Plane)

omit [Fintype X] [Nonempty X] in
theorem shrink1301 (L : PriceModel) (z : X → L.K) (n : ℕ) (f : ℕ → ℝ)
    (h : f 0 = 0) (hf : ∀ k, 0 ≤ f k) : cut1086 L z n f ≤ cut1086 L z n 0 := by
  refine (generate1086 L z n f h).le fun i => ?_
  exact L.shrink_scl (hf i.val) ((generate1086 L z n 0 rfl).mem i)

theorem positive1301 {I : Type} (d : I → ℝ) (i : I) (c : ℝ)
    {u ε : ℝ} (hu : 0 < u) (he : 0 ≤ ε) (k : ℕ) : 0 ≤ charges d c u ε i k := by
  apply mul_nonneg he
  exact (pen_zero ..).ge.trans (pen_mono _ hu (Nat.zero_le k))

omit [Fintype J] in
theorem ordinary1301 (M : J → Prop) (μ : J → ℝ) (c : ℝ)
    {u ε : ℝ} (hu : 0 < u) (he : 0 ≤ ε) (i : J) :
    masked1172 M μ c u ε i 0 = 0 ∧ ∀ k, 0 ≤ masked1172 M μ c u ε i k := by
  by_cases hi : M i
  · rw [masked1172, ite_eq_left hi]
    exact ⟨charges_zero ..,positive1301 μ i c hu he⟩
  · rw [masked1172, ite_eq_right hi]
    exact ⟨rfl,fun _ => le_rfl⟩

include hr in
theorem drop1301 (hq : Q.Generic p)
    (M : J → Prop) (μ : J → ℝ) (c : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    let T := raw1172 R b hb hs V hV site
    let T₀ := joint1106 N T r (last999 b) (S^2) hr
    let y := weights1172 q M μ c b ε X
    let z := PowerPrice.extend X (PowerPrice.wt q b) 0
    T₀.price Q p (load1107 N (last999 b) freq t S b y m α ε) ≤
      T₀.price Q p (load1107 N (last999 b) freq t S b z m α 0) := by
  intro T T₀ y z
  have hpos : 0 < (b:ℝ) := by exact_mod_cast hb
  apply le_trans (b:=T₀.price Q p (load1107 N (last999 b) freq t S b y m α 0))
  · dsimp only [T₀]
    rw [price1108 N T r hr Q p _ freq t S b y m α hq,
      original1108 N T r hr Q p _ freq t S b y m α hq]
    have hc : (rest1107 N T Q p (last999 b) freq t S b y m α).Sep :=
      (embed1105 T (aux1106 (D:=D) (n:=last999 b) N)).body_sep Q p _
    refine Costs.cost_mono _ (hc.add_right _) (hc.add_right _) (add_le_add le_rfl ?_)
    exact sum_le_sum fun i _ => Leg.atSite_mono
      (shrink1301 _ _ _ _ (charges_zero ..) (positive1301 m i α hpos he)) _
  · have h := ordinary1301 M μ c hpos he
    have hc : (frozen1172 R b N r Q p freq t S m α q V).Sep :=
      (Body.sep_view hV).add_right _
    have hcvt := convert1172 R b hb hs N r hr Q p freq t S m α q V hV site hq
    refine (hcvt (masked1172 M μ c b ε) (fun i => (h i).1)).le.trans
      (le_trans ?_ (hcvt 0 (fun _ => rfl)).ge)
    refine Costs.cost_mono _ (hc.add_right _) (hc.add_right _) (add_le_add le_rfl ?_)
    exact sum_le_sum fun i _ => Leg.atSite_mono
      (shrink1301 _ _ _ _ (h i).1 (h i).2) _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shrink1301
#print axioms Erdos366.Skeleton.Neutral.positive1301
#print axioms Erdos366.Skeleton.Neutral.ordinary1301
#print axioms Erdos366.Skeleton.Neutral.drop1301
