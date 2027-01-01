import AO76End

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {I U J K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}

/-- All the data required by both the body estimate and the reading comparison. -/
def Sites (Y S H : ℝ) (r : ℕ) (I U K : Sector) (P : Plane) (d : ℝ) : Prop :=
  Real.exp (Y+S) ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2*Real.exp (Y+S) ∧
  0 ≤ d ∧ (∀ a ∈ I, temp a P ≤ d) ∧ (∀ a ∈ U, H ≤ temp a P) ∧
  Real.log (modulus r) * (K.w ({0} ∪ {P}) - K.w {0}) ≤ H*S*Real.exp (-S)

theorem choose_sites (hY : 0 ≤ Y) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∃ r : ℕ, ∀ I U K : Sector, I.Bisect U K → ∃ P d, Sites Y S H r I U K P d := by
  obtain ⟨r,hm,hu,_,t,_,hg,site_choice⟩ := two_taps hY hS hH
  refine ⟨r,?_⟩
  intro I U K h
  obtain ⟨a,ha⟩ := boundary h
  obtain ⟨P,_,hp,hk,_⟩ := site_choice U K a ha
  obtain ⟨d,hd,hp'⟩ := dominate P I
  have hl : 0 ≤ Real.log (modulus r) := Real.log_nonneg (by
    unfold modulus; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) r)])
  exact ⟨P,d,hm,hu,hd,hp',hp,(mul_le_mul_of_nonneg_left hk hl).trans (by simpa using hg 1)⟩

theorem both_sites (hY : 0 ≤ Y) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∃ r q : ℕ, ∀ I U K J V : Sector, I.Bisect U K → U.Bisect J V →
    ∃ P d Q e, Sites Y S H r I U K P d ∧ Sites (Y+S) S H q U J V Q e := by
  obtain ⟨r,h⟩ := choose_sites hY hS hH
  obtain ⟨q,g⟩ := choose_sites (Y := Y+S) (by linarith) hS hH
  refine ⟨r,q,?_⟩
  intro I U K J V h₁ h₂
  obtain ⟨P,d,hp⟩ := h I U K h₁
  obtain ⟨Q,e,hq⟩ := g U J V h₂
  exact ⟨P,d,Q,e,hp,hq⟩

end
end Erdos366.Nested
