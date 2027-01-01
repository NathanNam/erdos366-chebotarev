import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Subtract kH before dividing by the unit c-k.  The precision 4/3 of
H-3 absorbs the possible one-unit loss from differentiating the inverse. -/
theorem cancel_three {p : Nat.Primes} {H c : PadicAlgCl p.val} {k : ℕ} {d e : ℝ}
    (hp : p.val = 3) (hc : JBound c 0 (-1)) (hv : VExact p.val (c - (k:PadicAlgCl p.val)) 0)
    (hh : JBound H 1 d) (hd : 0 < d) (ht : VBound p.val (H-3) (4/3))
    (he : JBound (c*(H-3)+3*(k:PadicAlgCl p.val)) 1 e) (he' : 0 < e) : False := by
  let δ : ℝ := min (1/3) (min d e)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hd he')
  have h1 : δ ≤ 1/3 := min_le_left ..
  have h2 : δ ≤ d := (min_le_right ..).trans (min_le_left ..)
  have h3 : δ ≤ e := (min_le_right ..).trans (min_le_right ..)
  have hk := JBound.natCast (p:=p.val) k
  have hu : JExact (c-(k:PadicAlgCl p.val)) 0 (-1) := (hc.sub (hk.mono le_rfl (by norm_num))).exact hv
  have hs : JBound ((c-(k:PadicAlgCl p.val))*(H-3)) (0+4/3) δ := by
    refine JBound.tighten (a:=1) ?_ (hv.bound.mul ht)
    rw [show (c-(k:PadicAlgCl p.val))*(H-3) = c*(H-3) + 3*(k:PadicAlgCl p.val) - (k:PadicAlgCl p.val)*H by ring]
    exact (he.mono le_rfl h3).sub ((hk.mul hh).mono (by norm_num)
      (le_min (by linarith) (by linarith)))
  have hu' := hs.div hu
  rw [mul_div_cancel_left₀ _ hv.ne] at hu'
  have hdiff : JBound (H-3) 1 δ := hu'.mono (by norm_num) (le_min (by linarith) (by linarith))
  have h := (hh.mono le_rfl h2).sub hdiff
  rw [sub_sub_cancel] at h
  exact hδ.not_ge (Factor366.three_max hp h)

end
end Full366

#print axioms Full366.cancel_three
