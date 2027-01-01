import SK1281End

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
abbrev signChoices1282 : Fintype (Var (bundle1279 Q pp P₀ U b) (coords1262 Q) → Bool) :=
  Fintype.ofFinite _
attribute [local instance] signChoices1282

variable [Nonempty P₀]
theorem arch1282 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hw : ∀ p : P₀, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (hb : 2 ≤ b) (hsize : b^2 ≤ Nat.card (bundle1279 Q pp P₀ U b))
    (env : Env (bundle1279 Q pp P₀ U b)) (view : View Plane (bundle1279 Q pp P₀ U b))
    (sep : view.Separates) (site : Ordinary1178 Q → Plane) (C₀ : ℝ) :
    ∃ R : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q), R.env = env ∧
      R.coeff = array1279 Q pp P₀ U b w e ∧
      (raw1172 R b (by omega) hsize view sep site).Arch e
        (fun σ => mixedRadius1176 (fun s => mode1178 Q s = true)
          (radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q)
            (denominators1263 Q U) (bound1178 Q) σ)
          (mass1178 Q) (C₀+1/2) b)
        (fun _ => ∑ s, @ite ℝ (mode1178 Q s = true) (Classical.propDecidable _)
          (b * (mass1178 Q s / 2 * (1+1/(b:ℝ)^2))) 0) id := by
  have hd (s) : denominators1263 Q U s ≠ 0 := by
    unfold denominators1263
    exact_mod_cast (U s).ne
  have hi (s) : IsIntegral ℤ (denominators1263 Q U s) := (U s).d.property
  have hm (s : Ordinary1178 Q) (z : (A s.1.1).X) :
      IsIntegral ℤ (denominators1263 Q U s * arg1162 (A s.1.1) s.1.2 z) := by
    have hne : ((U s).d : K) ≠ 0 := hd s
    rw [← hx,denominators1263,mul_div_cancel₀ _ hne]
    exact ((U s).x z).property
  let L₀ := letters996 P₀ b
  have : Nonempty L₀ := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  have : Nonempty (old1270 Q pp P₀ U b) := nonempty1269 Q pp U L₀
  let split := fun s => grow1281 (B:=noises1276 Q L₀) (order1269 Q pp U L₀ s)
  obtain ⟨R,hE,hR,hA⟩ := partition1178 Q P₀ b w hw split e
    (fun s z => final1268 Q pp U L₀ s z.1) (count1268 Q U)
    (fun s j z => part1268 Q pp U L₀ s j z.1)
    hφ (denominators1263 Q U) hd hi hm hb hsize env view sep site
    (fun i _ => atMost1268 Q U i) C₀
  refine ⟨R,hE,hR,?_⟩
  have eq : radii1177 (arg1178 Q (old1270 Q pp P₀ U b × noises1276 Q L₀))
      (temp1178 Q) (mode1178 Q) (denominators1263 Q U) (bound1178 Q) =
      radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q) (denominators1263 Q U)
        (bound1178 Q) := funext (common1281 Q U _)
  rw [← eq]
  exact hA


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signChoices1282
#print axioms Erdos366.Skeleton.Neutral.arch1282
