import A64Slot
import A64Floor

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 255000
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
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

variable [IsGalois ℚ E]

/-- An aligned jet at a common floor a. The transfer imposes the correction
on the very same arguments that supply the tensor master. -/
def frameJet (a : Plane) (I : Sector) (s : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :=
  ((multi Z E (block B I hx)).raw.shift a).transfer
    ((action Z E (l+1) m).act ((slotXi (prism v.resPrime) s g)^j)) (Probe.tap a)

theorem translated (a : Plane) (I : Sector) (s : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :
    (jetProbe B I s g j hx).raw.shift a = frameJet B a I s g j hx :=
  shift_ker _ _ _ _

theorem lemma_6_11 (a : Plane) (I : Sector) (hi : SimpleBand p b) (hb : 0 < logHaar b)
    (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hd : d ≠ 0) (hk : 1 ≤ k)
    (hX : max (nu v.resPrime u) (nu v.resPrime d) ≤ ceiling v.resPrime (l+1) m)
    (hE : max ((p:ℝ)^s * nu v.resPrime u) ((p:ℝ)^t * nu v.resPrime d) ≤
      (n:ℝ)*Real.log p)
    (hl : max j k+n-1 ≤ l+1) :
    let hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m) :=
      ⟨height_nonneg _ _,(le_max_left ..).trans hX⟩
    let hy : nu v.resPrime d ∈ Icc 0 (ceiling v.resPrime (l+1) m) :=
      ⟨height_nonneg _ _,(le_max_right ..).trans hX⟩
    let U := frameJet B a I s g j hx
    let V := frameJet B a I t h k hy
    let A := Supplies U V
    let C := Supplies (U.pull a (overLit Z E (l+1))) (V.pull a (overLit Z E (l+1)))
    let D := nu v.resPrime d ≤ min (nu v.resPrime u) (((j-k+1:ℕ):ℝ) * contact s g t h)
    (C ↔ A) ∧
    (A ↔ nu v.resPrime d ≤ nu v.resPrime u ∧
      (slotXi (prism v.resPrime) s g)^j ∈ slotJet t h d k) ∧
    (k ≤ j → (D → A) ∧ (¬ p ∣ j.choose (k-1) → (A ↔ D))) := by
  intro hx hy U V A C D
  have hM : max (nu v.resPrime u) (nu v.resPrime d) ∈
      Icc 0 (ceiling v.resPrime (l+1) m) := ⟨le_max_of_le_left hx.1,hX⟩
  have hA : A ↔ slotJet s g u j ≤ slotJet t h d k := by
    unfold A U V
    rw [← translated,← translated,supply_iff,shift_order_iff,← supply_iff]
    exact test B I (width_positive B.band hb) s g t h hx hy hu hd hk hE hl
  refine ⟨?_,hA.trans (inclusion s g t h hu hd j hk),fun hkj =>
    ⟨fun hc => hA.mpr (sufficient hne hu hd hk hkj hc),
     fun hn => hA.trans (sharp hne hu hd hk hkj hn)⟩⟩
  unfold C A U V
  rw [← translated,← translated,supply_iff,supply_iff,shift_order_pull,shift_order_iff]
  exact pull_supply _ (tensor_saturation E B I hM (complete_band B.band (prime_gt _) hi))
    (jetProbe B I s g j hx).floor (BProbe.raw_mono (below B I s g j hx hM (le_max_left ..)))
    (jetProbe B I t h k hy).floor (BProbe.raw_mono (below B I t h k hy hM (le_max_right ..)))

end
end Erdos366.Action
