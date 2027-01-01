import SK965End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


theorem hinge966 {H b r₀ r : ℝ} (hh : 0 ≤ H)
    (hb : H*r₀ ≤ b) (hr : 0 < r) :
    max 0 (H - b/r) ≤ max 0 (rise 0 H (Set.Ici r₀) r - b/r) := by
  by_cases e : r₀ ≤ r
  · rw [rise,ite_eq_left (show r ∈ Set.Ici r₀ from e),max_eq_right hh]
  have he : H ≤ b/r := (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left
    (lt_of_not_ge e).le hh).trans hb)
  rw [max_eq_left (sub_nonpos.mpr he)]
  exact le_max_left ..

theorem joint966 [WindowLaws L] [Bose] (base : Read L.series A)
    (z : Fin (N+1) → D → ∀ j, X j → L.R j)
    (x : Fin N → D → ∀ j, X j → L.R j)
    (hz : ∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (z k i j))
    (hx : ∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (x k i j))
    (l δ : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
    (a T : Fin (N+1) → ℝ) (R r₀ H B S : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B)
    (hc : ∀ k, |before961 a H k - a k - T k| ≤ B)
    (hs : ∀ k i, |δ k i| ≤ B*r₀)
    (hR : R ≤ B*r₀) (hS : 2*(4*B) < S) (hT : ∀ k, S ≤ T k)
    (hstep : ∀ k : Fin N, T k.succ = S)
    (horder : ∀ i, StrictMono fun k => l k i)
    (hl : ∀ k i, r₀ ≤ l k i)
    (hw₀ : ∀ i, H*r₀ ≤ (coeff962 l δ T) 0 i) (hp : ∀ k : Fin N, ∀ i, R < (coeff962 l δ T) k.succ i)
    (hsep : ∀ k : Fin N, ∀ i j, l k.succ i < l k.succ j →
      (coeff962 l δ T) k.succ i + R * ((Fintype.card D : ℝ) + 1) ≤ (coeff962 l δ T) k.succ j)
    (M : Fin N → L.I → Matrix D D L.B)
    (hmatrix : ∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 ((coeff962 l δ T) k.succ) R t i/L.b m)))
    (he : ∀ k : Fin N, ∀ᶠ j in L.U, ∀ t s, z k.castSucc t j s = x k t j s +
      ∑ i, L.red j (M k j.1 t i) * z k.succ i j s)
    (ht : demand944 (Cut.full I) A (z (Fin.last N)) (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base)
    (hsupply : ∀ k : Fin N, demand944 (Cut.full I) A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) ((coeff962 l δ T) k.succ)
        R r₀ (a k.castSucc) (a k.succ)) ≤ base) :
    (base ⊔ demand944 (Cut.full I) A (z 0)
      (fun i r => max 0 (H - coeff962 l δ T 0 i/r))).UB base
      (Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) +
      ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) := by
  have hw (k : Fin (N+1)) (i) : 0 ≤ coeff962 l δ T k i := by
    cases k using Fin.cases with
    | zero => exact (mul_nonneg hh h₀.le).trans (hw₀ i)
    | succ k => exact (hr.trans (hp k i)).le
  have hcost := sum965 L I l δ h a T hr h₀ hh ha hm hB hc hs hR hS hT hstep horder hl hw
  have hub := ranked950 (Cut.full I) A base z x hz hx l (coeff962 l δ T) h a R r₀ H
    hi hr h₀ ha hl (hw 0) hp hsep M hmatrix he ht hsupply
  refine (hub.weaken (sub_le_iff_le_add.mp hcost)).mono (sup_le_sup le_rfl ?_) le_rfl
  unfold demand944
  refine Finset.sup_le fun i hi' => le_trans (Probe.read_mono (hz 0 i) ?_)
    (Finset.le_sup (f:=fun i => (L.view (Cut.full I) .id 0
      (fun r => max 0 (rise 0 H (Set.Ici r₀) r - coeff962 l δ T 0 i/r))).read (z 0 i)) hi')
  have hp' : 0 < coeff962 l δ T 0 i := by
    have hb : 0 ≤ B := le_trans (by positivity) hB
    have hu : 0 ≤ T 0 := (le_trans (by positivity) hS.le).trans (hT _)
    have hv : B*r₀ < T 0*l 0 i :=
      (mul_lt_mul_of_pos_right (by linarith only [hb,hS,hT 0] : B < T 0) h₀).trans_le
        (mul_le_mul_of_nonneg_left (hl _ _) hu)
    unfold coeff962
    linarith only [hv,(abs_le.mp (hs 0 i)).1]
  exact view_mono (Radial.hinge 0 H hp')
    ((ray949 r₀ H h₀).tilt (hw 0 i)) (fun _ => hinge966 hh (hw₀ i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hinge966
#print axioms Erdos366.Skeleton.Neutral.joint966
