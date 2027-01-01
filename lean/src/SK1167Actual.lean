import SK1167Family
import SK1167Weights
import SK1167Ray
import SK1167Spacing
import SK1155End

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


open Gauss MvPolynomial Erdos366.Hermite Erdos366.Affine
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 4900000
set_option maxRecDepth 87000
variable {Λ X K F J : Type} [Field K] [NumberField K] [Field F] [CharZero F] {ι : K →+* F}
    (S₀ : Gauss.System ι) {I D : Λ → Type} (N : Λ → ℕ) [Fintype Λ] [Finite J]
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] [∀ a, Fintype (I a)]
    (T : Trial F J X) (r c : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
    (b : ℕ) (W : ∀ a, Plan692 (I a) (D a) (N a)) {φ : K →+* ℂ}
    (R : ∀ a, Run692 K (W a) φ)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
    (Phi : ∀ a, MvPolynomial (I a) K)
local notation "ν₀" => Layout1106 D N J n
local notation "L₀" => S₀.cold.lab
local notation "τ₀" => S₀.arena.emb
local notation "Y₀" => fun a => ray1113 (W a) (R a) ι (place1076 (J:=J) (P:=Mark1106 D n) a) (r a) (c a)
local notation "Z₀" => fun a => placed1119 (W a) ι (place1076 (J:=J) (P:=Mark1106 D n) a) (Z a)

/-- Φ in the shared alphabet. Each cascade has its own variables and all
cascades use the same gate at none. -/
def phi1167 (ι : K →+* F) (n : ℕ) (a : Λ) : MvPolynomial (Option (Layout1106 D N J n)) F :=
  1 + (1 - MvPolynomial.X none) *
    rename (some ∘ place1076 a ∘ align1074 (W a)) (MvPolynomial.map ι (Phi a))

def perturbed1167 (w : Option ν₀ → ℝ) : Body (S₀.cold.lab) X :=
  auxBody1155 T (some ∘ aux1106 (D:=D) (n:=n) N) S₀.arena S₀.cold w +
  (∑ a, box1167 L₀ b (input1167 (W a) (R a) ι (place1076 a)
    (r a) (c a) τ₀ (S₀.arena.x w))).atSite (up H)

theorem apply1167 (w : Option ν₀ → ℝ)
    (hn : n+1 = b^2)
    (hP : ∀ a, constantCoeff (Phi a) = 0)
    (hZ : ∀ a i j, constantCoeff (Z a i j) = 0)
    (hm : ∀ a i j, S₀.arena.x w (some (marker1117 N n a i j)) ∈ S₀.cold.lab.int)
    (h : ∀ a, Erdos366.Affine.Basis S₀.cold.lab.int τ₀
      (S₀.arena.x w ∘ some ∘ place1076 a ∘ align1074 (W a))
      (S₀.arena.x w none) (W a).e (W a).l) :
    (deform197 (joint1106 N T r n H hr) (fun u k =>
      (∏ a, phi1167 (J:=J) N W Phi ι n a ^ b) *
        array1118 N T r n H hr b (Y₀) (Z₀) u k)).mapCoeff (S₀.arena.eval w) ∈
      (perturbed1167 S₀ N T r c n H b W R w).lower := by
  let z := S₀.arena.x w
  have hq (q : ℚ) : algebraMap ℚ S₀.B q ∈ S₀.cold.lab.int := by
    change S₀.cold.av (algebraMap ℚ S₀.B q) ≤ 1
    rw [← S₀.arena.emb.map_rat_algebraMap,S₀.cold_emb]
    exact trivAV_le_one _
  refine family1167 N T r n H hr b (Y₀) (Z₀) L₀ τ₀ z
    (fun a => input1167 (W a) (R a) ι (place1076 a) (r a) (c a) τ₀ z)
    (phi1167 N W Phi ι n) _ (generate1155 T (some ∘ aux1106 N) S₀.arena S₀.cold w)
    hn hq ?_ hm ?_ ?_
  · intro a
    simp only [phi1167, map_add, map_one, map_mul, map_sub, eval₂Hom_X',eval₂Hom_rename,
      coe_eval₂Hom,eval₂_map]
    exact multiplier1167 (W a) ι (place1076 a) S₀.cold.lab.int τ₀ z (h a) (Phi a) (hP a)
  · exact fun a => twist1167 (W a) ι (place1076 a) S₀.cold.lab.int τ₀ z (h a) (Z a) (hZ a)
  · exact fun a => ray1167 (W a) (R a) ι (place1076 a) (r a) (c a) S₀.cold.lab.int τ₀ z (h a)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phi1167
#print axioms Erdos366.Skeleton.Neutral.perturbed1167
#print axioms Erdos366.Skeleton.Neutral.apply1167
