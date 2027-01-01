import SK1157Torus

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


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {K F X A J : Type} [Field K] [Field F] {I : A → Type}
    [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X]
    (R : Rig F X I) (σ : F →+* ℂ)


theorem archEntry1157 (x : X) (z : Var X I → ℂ) (u : ℝ)
    (h : ∀ k : ∀ a, R.trial.idx a,
        (∏ a, ‖MvPolynomial.eval₂Hom σ z (R.trial.coeff a (k a) x)‖) ≤ exp u)
    (a : A) (k : Fin (Nat.card X)) {r θ : ℝ}
    (hm : ‖PowerPrice.mark z a k‖ = exp θ) :
    0 ≤ u ∧ (exp r ≤ ‖R.signal σ (sig z) a x‖ → k.val * r + θ ≤ u) := by
  have h₀ := torusPoint1157 R σ x z u h a ⟨0,Nat.card_pos⟩
  constructor
  · exact exp_le_exp.mp (by simpa [PowerPrice.mark] using h₀)
  intro hr
  refine exp_le_exp.mp ?_
  rw [add_comm,exp_add,exp_nat_mul,← hm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hr _) (norm_nonneg _)).trans
    (torusPoint1157 R σ x z u h a k)

variable [Fintype J] [Nonempty J]

/-- One unit noise coefficient forces a tradeoff even with arbitrary other
    signals, other legs and sign choices. Flip only its phase. -/
theorem trade1157 (e : K →+* F) (radius : (K →+* ℂ) → Var X I → ℝ)
    (G₀ : (K →+* ℂ) → ℝ) (sign : J → Var X I → Bool)
    (hA : R.trial.Arch e radius G₀ sign) (a : A) (i : I a)
    (hu : ∀ x, ‖σ (R.coeff a i x)‖ = 1)
    (k : Fin (Nat.card X)) (hk : k.val ≠ 0) :
    k.val * radius (σ.comp e) (.inl ⟨a,i⟩) + radius (σ.comp e) (.inr (a,k)) ≤
      2 * G₀ (σ.comp e) := by
  let r := radius (σ.comp e)
  let z : Var X I → ℂ := fun t => ↑(exp (r t))
  let w : Var X I → ℂ := fun t => if t = .inl ⟨a,i⟩ then -z t else z t
  have hz (v) : ‖z v‖ = exp (r v) := by simp [z]
  have hw (v) : ‖w v‖ = exp (r v) := by unfold w; split <;> simp [hz]
  obtain ⟨B,hB,hB'⟩ := hA σ z hz
  obtain ⟨C,hC,hC'⟩ := hA σ w hw
  let s := fun (j : J) (f : Var X I → ℂ) t => if sign j t then -f t else f t
  have hn (j : J) (f : Var X I → ℂ) (t) : ‖s j f t‖ = ‖f t‖ := by
    unfold s; split <;> simp
  have hpoint (j : J) (x : X) :
      k.val * r (.inl ⟨a,i⟩) + r (.inr (a,k)) ≤ B j x + C j x := by
    have hb := archEntry1157 R σ x (s j z) (B j x) (hB j x) a k
      (r:=r (.inl ⟨a,i⟩)) (θ:=r (.inr (a,k))) (by simp [PowerPrice.mark,hk,hn,hz])
    have hc := archEntry1157 R σ x (s j w) (C j x) (hC j x) a k
      (r:=r (.inl ⟨a,i⟩)) (θ:=r (.inr (a,k))) (by simp [PowerPrice.mark,hk,hn,hw])
    have hflip := flip1157 R σ (s j z) (s j w) a i (by simp [sig,s,w]; split <;> simp)
      (by intro t ht; simp [sig,s,w,ht]) x (hu x)
    rw [show ‖sig (s j z) a i‖ = exp (r (.inl ⟨a,i⟩)) from (hn j z _).trans (hz _)] at hflip
    rcases hflip with h | h
    · exact (hb.2 h).trans (le_add_of_nonneg_right hc.1)
    · exact (hc.2 h).trans (le_add_of_nonneg_left hb.1)
  have hmean : k.val * r (.inl ⟨a,i⟩) + r (.inr (a,k)) ≤ 𝔼 j, 𝔼 x, (B j x + C j x) := by
    simpa only [Fintype.expect_const] using
      (expect_le_expect (s:=univ) fun j _ => expect_le_expect (s:=univ) fun x _ => hpoint j x)
  simp only [expect_add_distrib] at hmean
  rw [two_mul]
  exact hmean.trans (add_le_add hB' hC')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.archEntry1157
#print axioms Erdos366.Skeleton.Neutral.trade1157
