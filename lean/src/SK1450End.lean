import SK1449End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open SectorTap Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) (g : Factor)
    (y : Exact1162 T) (m : ℕ) [NeZero m]

def finite1450 : Tap1162 (env1162 T) where
  Y := Fin y.rank → ZMod m
  c := y.c
  h := y.h
  f x i := y.x x i
  typed := y.typed.post (fun z i => (z i : ZMod m))

def observe1450 (e : Tap1162 (env1162 T)) : Read L.series (fun _ => env1162 T) :=
  (Probe.mask (I := e.c.I) (X := fun _ => e.Y)
    e.c.J 0 (up (max 0 ((e.h-a)/g.val)))).read (fun _ => e.f)

def mask1450 (p : L.ι → ℕ) [∀ j, NeZero (p j)] : Read L.series (fun _ => env1162 T) :=
  (Probe.mask (I := y.c.I) (X := fun j => Fin y.rank → ZMod (p j))
    y.c.J 0 (up (max 0 ((y.h-a)/g.val)))).read (fun j x i => (y.x x i : ZMod (p j)))

def coord1450 (s : T.X) (j : Fin y.rank) := Rat.ringOfIntegersEquiv.symm (y.x s j)

theorem match1450 (p : L.ι → ℕ) [∀ j, NeZero (p j)] :
    residues1448 L.series (env1162 T) y.c (max 0 (y.h-a)/g.val) (coord1450 T y) p =
      mask1450 T L a g y p := by
  have he : max 0 (y.h-a)/g.val = max 0 ((y.h-a)/g.val) := by
    rw [div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_nonneg.mpr g.property.le),zero_mul,
      div_eq_mul_inv]
  unfold mask1450 residues1448
  rw [he]
  congr 1
  funext j s i
  change (Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm (y.x s i)) : ZMod (p j)) = _
  rw [RingEquiv.apply_symm_apply]

theorem approx1450 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r] (u : Factor) (w : FinPlace K)
      (c : ℝ) (N : ScaledModel w c),
      let Y := observe1450 T N a u (finite1450 T y r)
      let Z := mask1450 T N a u y (seq N.U)
      Y.UB Z (Asymptotic.const N.U (ε/u.val)) ∧ Z.UB Y (Asymptotic.const N.U (ε/u.val)) := by
  have hf : (env1162 T).Typed y.c.I (coord1450 T y) :=
    y.typed.post (fun z i => Rat.ringOfIntegersEquiv.symm (z i))
  filter_upwards [both1449 _ hf (max 0 (y.h-a)) (le_max_left ..) ε he] with r hr
  intro _ u w c N
  have h := hr u N.series
  dsimp only at h
  erw [match1450 T N a u y (fun _ => r),match1450 T N a u y (seq N.U)] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite1450
#print axioms Erdos366.Skeleton.Neutral.observe1450
#print axioms Erdos366.Skeleton.Neutral.mask1450
#print axioms Erdos366.Skeleton.Neutral.coord1450
#print axioms Erdos366.Skeleton.Neutral.match1450
#print axioms Erdos366.Skeleton.Neutral.approx1450
