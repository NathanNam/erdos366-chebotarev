import C64Complete
import C64Tensor
import U68Source
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Cone

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Jets

theorem library_profiles : Profiles := @profiles (@bose Cone.costs)
attribute [local instance] library_profiles
variable {Z} {b : Set ℝ} {l m n : ℕ} (B : Frame Z (l+1) m b)

theorem bound (I : Sector) {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    {z : Tilt v.resPrime} (hz : z ≠ 0) (hy : nu v.resPrime z ≤ x)
    (Q : BProbe Z.series I (T Z (l+1))) (hq : Q ≤ block B I hx)
    (ht : Q.pull (mult (coeff Z (l+1) m z)) ≤ ⊥)
    (hp : Q.pull (mult (fun _ => p)) ≤ ⊥) :
    Q.cap ≤ nu v.resPrime z * width b :=
  two_annihilators B I hx hz hy Q hq ht hp

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d w : Tilt v.resPrime} {j k : ℕ}

/-- The frame and literal pull are fixed. The remaining column laws are
the interval, sum and length requirements on the assignment col. -/
theorem transfer (I : Sector) (hi : SimpleBand p b) (hb : 0 < logHaar b)
    (hx : nu v.resPrime w ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hd : d ≠ 0) (hw : w ≠ 0)
    (hX : nu v.resPrime w = max (nu v.resPrime u) (nu v.resPrime d)) (hk : 1 ≤ k)
    (hE : max ((p:ℝ)^s * nu v.resPrime u) ((p:ℝ)^t * nu v.resPrime d) ≤
      (n:ℝ)*Real.log p)
    (hl : max j k+n-1 ≤ l+1)
    {col : Ideal ((prism v.resPrime).R E) →
      Probe Z.series I (fun i => Over E (T Z (l+1) i))}
    (hc : Erdos366.Jets.Columns 0 (overBlock Z E (block B I hx))
      (BProbe.scale Z.U I (width b)) (floorIdeal E w (l+1)) col) :
    let U := slotJet s g u j
    let V := slotJet t h d k
    let A := Supplies (col U) (col V)
    let C := Supplies ((col U).pull 0 (overLit Z E (l+1))) ((col V).pull 0 (overLit Z E (l+1)))
    let D := nu v.resPrime d ≤ min (nu v.resPrime u) (((j-k+1:ℕ):ℝ) * contact s g t h)
    (C ↔ A) ∧
    (A ↔ nu v.resPrime d ≤ nu v.resPrime u ∧ (slotXi (prism v.resPrime) s g)^j ∈ V) ∧
    (k ≤ j → (D → A) ∧ (¬ p ∣ j.choose (k-1) → (A ↔ D))) :=
  lemma_6_11_from_columns _ hne hu hd hw hX hk hE hl (density_ne (Z := Z) I (width_positive B.band hb))
    hc (tensor_saturation E B I hx (complete_band B.band (prime_gt _) hi))

end
end Erdos366.Columns
