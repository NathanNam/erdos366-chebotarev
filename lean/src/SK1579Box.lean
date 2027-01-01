import SK1577End
import SK1569End
import SK1565End
import SK1518End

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

def primary1579 (i : K) := candidate (budget B.J B.P e k) (a i) (v i)

def magnify1579 (i : K) := exp (t (primary1579 B a v i) + offset1518 d) / κ

omit [IsGalois ℚ E] [Fintype K] in
theorem pos1579 (hκ : 0 < κ) (i : K) : 0 < magnify1579 d B t a v (κ:=κ) i := by
  exact div_pos (exp_pos _) hκ

def auxiliary1579 (a : extra1577 B) : Band :=
  (extraBand1577 B t hc cap a).scale κ⁻¹ (inv_pos.mpr hκ)

def location1579 : (K × Fin d.mesh.N) ⊕ extra1577 B → Fin (lengthOf B) :=
  Sum.elim (fun z => primary1579 B a v z.1) (fun u => (extraRaw1577 B u).1)

def physical1579 := panel1569 d (magnify1579 d B t a v (κ:=κ)) (pos1579 d B t a v hκ)
  (auxiliary1579 B t hc cap hκ)

omit [IsGalois ℚ E] [Fintype K] in
theorem box1579 (hw : 2 * span1518 d ≤ (G:ℝ)) :
    ∀ i, ∀ x ∈ physical1579 d B t a v hc cap hκ i,
      |log x + log κ - t (location1579 d B a v i)| ≤ (G:ℝ)/2 := by
  rintro (⟨i,m⟩|u) x hx
  · have h := bounded1567 d _ (pos1579 d B t a v hκ i) m x hx
    change |log x + log κ - t (primary1579 B a v i)| ≤ _
    unfold magnify1579 at h
    rw [log_div (exp_pos _).ne' hκ.ne',log_exp] at h
    unfold span1518 offset1518 at hw
    unfold offset1518 at h
    exact abs_le.mpr ⟨by linarith [neg_le_abs (log (d.mesh.z 0)), Nat.cast_nonneg (α:=ℝ) G],
      by linarith [le_abs_self (log (d.mesh.z d.mesh.N))]⟩
  · change x ∈ (extraBand1577 B t hc cap u).scale κ⁻¹ (inv_pos.mpr hκ) at hx
    have p := Band.mem_pos _ hx
    rw [Band.mem_scale,div_inv_eq_mul] at hx
    have r := extraBox1577 B t hc cap u _ hx
    rw [log_mul p.ne' hκ.ne'] at r
    exact r

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primary1579
#print axioms Erdos366.Skeleton.Neutral.magnify1579
#print axioms Erdos366.Skeleton.Neutral.pos1579
#print axioms Erdos366.Skeleton.Neutral.auxiliary1579
#print axioms Erdos366.Skeleton.Neutral.location1579
#print axioms Erdos366.Skeleton.Neutral.physical1579
#print axioms Erdos366.Skeleton.Neutral.box1579
