import AR76Tree

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I B C J : Sector} {h r : ℝ}
    {t v : Tree β δ} {f : δ → ∀ i, G i →+ G i →+ G i} {x : β → W.Val G} {y z : W.Val G}

theorem step {a a' b b' : W.Val G}
    (l : B ≤ I) (k : C ≤ I) (j : J ≤ I) (g : Shares B C J)
    (m : ∀ i, G i →+ G i →+ G i) (hr : 0 ≤ r) (rh : r ≤ h)
    (ha : W.Has (Probe.tap 0 : Probe T B G) a) (ha' : W.Has (Probe.tap 0 : Probe T B G) a')
    (hb : W.Has (Probe.tap 0 : Probe T C G) b) (hb' : W.Has (Probe.tap 0 : Probe T C G) b')
    (da : W.At (up (3*r)) (a-a')) (db : W.At (up (3*r)) (b-b'))
    (py : Piece W I J h (mix W m a b) y) (pz : Piece W I J h (mix W m a' b') z) :
    W.At (up r) (y-z) := by
  have first : W.Has (Probe.mask J 0 (up (3*r/3)) : Probe T I G)
      (mix W m a' b' - mix W m a b) := by
    have rev : W.At (up (3*r)) (a'-a) := by simpa only [neg_sub] using da.neg
    have rev' : W.At (up (3*r)) (b'-b) := by simpa only [neg_sub] using db.neg
    exact raw_change m l k j g (by positivity) ha'.typed ha.typed hb'.typed hb.typed
      (World.has_tap.mp ha').2 (World.has_tap.mp ha).2
      (World.has_tap.mp hb').2 (World.has_tap.mp hb).2 rev rev'
  rw [show 3*r/3=r by ring] at first
  have cut : W.Has (Probe.mask J (up 0) (up (min r h)) : Probe T I G)
      (mix W m a' b' - z) := by
    rw [up_zero,min_eq_left rh]
    exact pz.2.mono (Probe.mask_mono j (fun t _ => by simpa only [temp_up] using rh))
  have e := transmit j py.1.typed pz.1.typed first py.2 cut
  rwa [min_eq_left rh] at e

theorem height_split {l k : ℕ} (hr : 0 ≤ r) (bound : r * 3^(max l k + 1) ≤ 3*h) :
    r ≤ h ∧ (3*r) * 3^l ≤ 3*h ∧ (3*r) * 3^k ≤ 3*h := by
  have small (j : ℕ) (hj : j ≤ max l k) : 3*r * 3^j ≤ 3*h := by
    rw [pow_succ] at bound
    calc
      _ ≤ 3*r * 3^(max l k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ ≤ _ := by linarith only [bound]
  have e := small 0 (Nat.zero_le _)
  rw [pow_zero,mul_one] at e
  exact ⟨by linarith,small _ (le_max_left _ _),small _ (le_max_right _ _)⟩

end
end Erdos366.QuotientTerm
