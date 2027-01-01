import ClassGlobal
import ClassRate
import SplitCeiling

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

def Small (n : ℕ) : Prop :=
  (∃ h : ℕ, n=3*h^2) ∨ (∃ u l : ℕ, n+1=u^3 ∧ u=1+3*l^2)

theorem small_fits {n : ℕ} (hn : 0<n) (hs : Small n)
    {X : Qbar} {w v : Fin 4 → Qbar} (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) :
    ∀ ω : Qbar, hex.Root ω → Fits w v ω := by
  rcases hs with ⟨l,hl⟩ | ⟨u,l,he,hl⟩
  · apply frame_three h h' hx (by omega) (by omega) (l:=l)
    rw [hl]
    push_cast
    ring
  · have hu : 1 < u := by
      by_contra! ht
      have b := Nat.pow_le_pow_left ht 3
      rw [one_pow] at b
      omega
    have hb : ((-(n:ℤ):ℤ):Qbar)=1-(u:Qbar)^3 := by
      have e : (n:Qbar)+1=(u:Qbar)^3 := by exact_mod_cast he
      push_cast
      linear_combination -e
    exact Split366.frame h h' hx (by omega) u l hu hl hb

theorem pay {n : ℕ} (hn : 2^182 ≤ n) (h3 : Good3 n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) (s : Bool)
    (hs : s=true → Small n) :
    unitCost * (log (mass (n+1)) + (atTwo (n+1) : ℝ)*log 2) + (1/4)*log 3
        < (if s then 4.59009 else 5.28323) := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have hpos : 0<n := by omega
  have up := log_le_log (by exact_mod_cast hpos : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (by decide : 0 < 2)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  have loc := rates hpos h3 hf hg h h' hx
  cases s
  · have z := OcticGlobal.bound Consecutive366.comparison h h' hx big
      (by norm_num : (1:ℝ)<3.87) (bill (n+1)) loc
    rw [eb] at z
    simp only [Bool.false_eq_true,ite_false]
    unfold unitCost at z ⊢
    linarith only [z,up,OcticScore.sharper_cost]
  · have z := frame_bound Consecutive366.comparison h h' hx
      (small_fits hpos (hs rfl) h h' hx) big (by norm_num : (1:ℝ)<3.87) (bill (n+1)) loc
    rw [eb] at z
    rw [ite_eq_left rfl]
    unfold unitCost at z ⊢
    linarith only [z,up,Split366.numeric]

end
end Class366
#print axioms Class366.small_fits
#print axioms Class366.pay
