import SK1726End
import SK1708End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 990000
set_option maxRecDepth 18500
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {A : Type} [Fintype A] (u : Readings E A G)
  (α : Fin u.A) (b : Fin (batch G))

omit [IsGalois ℚ E] in
theorem blend1729 {h w H : ℝ} (hh : 0 ≤ h) (hw : h ≤ w) (hp : w ≤ H)
    (Q : ℝ → Read Z.series (fun _ => u.env)) :
    let δ := (w-h)/2
    (∀ y ∈ Set.Icc (0:ℝ) δ, ∀ z ∈ Set.Icc (0:ℝ) δ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q y) (Q z) (Q ((1-θ)*y+θ*z))) →
    ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q (y*δ)) (Q (z*δ)) (Q (Erdos366.Raise.mix θ (y*δ) (z*δ))) := by
  have _ := hh.trans (hw.trans hp)
  intro δ hf θ hθ y hy z hz
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hw) (by norm_num)
  have ok (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : x*δ ∈ Set.Icc (0:ℝ) δ :=
    ⟨mul_nonneg hx.1 hd,mul_le_of_le_one_left hd hx.2⟩
  exact hf _ (ok _ hy) _ (ok _ hz) θ hθ

omit [IsGalois ℚ E] in
theorem residueCurve1729 (v₁ : FinPlace E) (c : A → rf186 v₁)
    (pr : Finset Nat.Primes) (l : ℕ) {h w H : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) (hp : w ≤ H) :
    let Q := fun z => (Read.tap (up (u.floor α+H/2+z)) (fun _ y =>
      ∑ j, c j * residueMap v₁ (signal u α b (ident1615 E A j) y)) :
        Read Z.series (fun _ => u.env))
    let δ := (w-h)/2
    Q 0 ≤ (middle1638 u pr l (H/2)).read Z ∧
    ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q (y*δ)) (Q (z*δ)) (Q (Erdos366.Raise.mix θ (y*δ) (z*δ))) := by
  intro Q δ
  constructor
  · unfold Q
    rw [add_zero]
    exact weightedTap1726 Z u α b (residueMap v₁) c pr l (H/2)
  · refine blend1729 Z u hh hw hp Q ?_
    exact (tap1652 Z (u.floor α) (fun _ => u.env) hh hw hp
      (fun _ y => ∑ j, c j * residueMap v₁ (signal u α b (ident1615 E A j) y))).2.2.1

theorem jetCurve1729 (g : Gal(E/ℚ)) (W : Band) {q N r s : ℕ}
    (c : A → ModO E (v.resPrime.val^r))
    (pr : Finset Nat.Primes) (l : ℕ) {h w H : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) (hp : w ≤ H)
    (ha : 0 ≤ u.floor α) (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (he : W.hi*(u.floor α+H) ≤ Erdos366.Rho.top v.resPrime N r s) :
    let Q := fun z => ((arithmetic Z u.out (incl v) g 0 q r s (W.up 0 (u.floor α+H/2+z))).read
      (fun _ y => ∑ j, c j * modO (v.resPrime.val^r) (signal u α b (ident1615 E A j) y)) :
        Read Z.series (fun _ => u.env))
    let δ := (w-h)/2
    Q 0 ≤ (middle1638 u pr l (H/2)).read Z ∧
    ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q (y*δ)) (Q (z*δ)) (Q (Erdos366.Raise.mix θ (y*δ) (z*δ))) := by
  intro Q δ
  constructor
  · unfold Q
    rw [add_zero]
    exact weightedJet1726 Z u α b g W c pr l (H/2) hκ
      (add_nonneg ha (div_nonneg (hh.trans (hw.trans hp)) (by norm_num)))
  · refine blend1729 Z u hh hw hp Q ?_
    exact (jet1708 Z u.out g W hκ hq hn hr hs ha hh hw hp he _
      (weightedTyped1726 u α b (modO (v.resPrime.val^r)) c)).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blend1729
#print axioms Erdos366.Skeleton.Neutral.residueCurve1729
#print axioms Erdos366.Skeleton.Neutral.jetCurve1729
