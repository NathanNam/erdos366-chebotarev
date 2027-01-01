import SK1293End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

theorem same1294 {X J : Type} [Fintype J] {ι : J → Type} [∀ s, Fintype (ι s)]
    [Fintype X] [Nonempty X] (R T : Rig F X ι) (he : R.env = T.env) (hc : R.coeff = T.coeff)
    (hb : 0 < b) (hs : b^2 ≤ Nat.card X) (V : View Plane X) (hv : V.Separates) (t : J → Plane) :
    raw1172 R b hb hs V hv t = raw1172 T b hb hs V hv t := by
  cases R
  cases T
  dsimp only at he hc
  subst_vars
  rfl

theorem supply1294 (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) =
      arg1162 (A i.1.1) i.1.2 z)
    (hw : ∀ p : P₀, IsPrimitiveRoot (w p) (gridSize b p.val - 1)) :
    ∃ Y : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q),
      Y.env = env1276 Q pp U (letters996 P₀ b) ∧ Y.coeff = array1279 Q pp P₀ U b w e := by
  have hc (s : Ordinary1178 Q) : IsIntegral ℤ (e (denominators1263 Q U s)) :=
    ((U s).d.property).map e.toIntAlgHom
  have hi (s : Ordinary1178 Q) (z) (h : mode1178 Q s = true) :
      IsIntegral ℤ (e (arg1178 Q (old1270 Q pp P₀ U b) s z)) :=
    ((active1178 Q s h).2 (z.1 s.1.1)).map e.toIntAlgHom
  have hr (s : Ordinary1178 Q) (z) (_ : mode1178 Q s ≠ true) :
      IsIntegral ℤ (e (denominators1263 Q U s * arg1178 Q (old1270 Q pp P₀ U b) s z)) := by
    apply IsIntegral.map e.toIntAlgHom
    have hd : ((U s).d : K) ≠ 0 := by exact_mod_cast (U s).ne
    rw [denominators1263,arg1178,← hx,mul_div_cancel₀ _ hd]
    exact ((U s).x _).property
  let aux := rig1177 P₀ b w (order1269 Q pp U (letters996 P₀ b)) e
    (arg1178 Q (old1270 Q pp P₀ U b)) (final1268 Q pp U (letters996 P₀ b)) (mode1178 Q)
    (denominators1263 Q U) (count1268 Q U) (part1268 Q pp U (letters996 P₀ b))
    (env1274 Q pp U (letters996 P₀ b)) hw hc hi hr
  exact ⟨⟨env1276 Q pp U (letters996 P₀ b),View.copy 0 id,aux.top,array1279 Q pp P₀ U b w e,
    fun _ _ h => h rfl, fun i k z => aux.integral i k z.1⟩,rfl,rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.same1294
#print axioms Erdos366.Skeleton.Neutral.supply1294
