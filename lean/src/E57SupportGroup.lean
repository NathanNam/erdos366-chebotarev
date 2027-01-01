import E57SupportScore

namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MvPolynomial
variable {ι n R : Type} [CommRing R]

variable {e : n → ι} {l : n → ℝ} {k i : n} {P : MvPolynomial ι R}

theorem trans_has_factor (hp : Fits (Trans e l k i) P) : Fits (Local e l k) P := by
  intro m hm
  rcases hp m hm with ⟨r,hk,_,_,rfl⟩ | ⟨r,_,hk,_,hu⟩
  · exact ⟨r,hk,le_rfl⟩
  exact ⟨r,hk,le_self_add.trans hu⟩

/-- Spectral 4434–4435. The two-factor lower bound counts both copies
even when both labels coincide. -/
theorem score_pair {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (ho : ∀ k r, l k ≤ l r → w (e k) ≤ w (e r)) {d : ℝ} (hd : 0 ≤ d)
    (hp : Fits (fun m => ∃ r t, l k ≤ l r ∧ l i ≤ l t ∧
      Finsupp.single (e r) 1 + Finsupp.single (e t) 1 ≤ m) P) :
    Above (Option.elim' (-d) w) (w (e k) + w (e i) - d) ((1-X none) * rename some P) := by
  apply score_gate hd
  intro m hm
  obtain ⟨r,t,hk,hi,hu⟩ := hp m hm
  have h := weight_mono hw hu
  rw [weight_add,weight_single,weight_single] at h
  exact (add_le_add (ho k r hk) (ho i t hi)).trans h

variable {S : Type} [CommRing S] (A : Subring S) (f : R →+* S) (v : ι → S) (D : S)
  (hc : ∀ a, f a ∈ A) (hv : ∀ j, v j ∈ A) (hd : ∀ r, D * v (e r) ∈ A)

include hc hv hd

/-- Spectral 4440–4448. D itself need not belong to the ring. Each
monomial lets us pair D with a variable from the specified edge. -/
theorem group_local (hp : Fits (Local e l k) P) :
    eval₂ f (Option.elim' D v) ((1-X none) * rename some P) ∈ A := by
  rw [eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_rename]
  change (1-D) * eval₂ f v P ∈ A
  rw [P.as_sum,eval₂_sum,Finset.mul_sum]
  apply A.sum_mem
  intro m hm
  obtain ⟨r,_,hu⟩ := hp m hm
  obtain ⟨u,h⟩ := exists_add_of_le hu
  rw [add_comm] at h
  generalize P.coeff m = a
  rw [h,monomial_add_single,pow_one,eval₂_mul,eval₂_X,mul_left_comm]
  apply A.mul_mem
  · rw [eval₂_monomial]
    exact A.mul_mem (hc a) (A.prod_mem (fun j _ => A.pow_mem (hv j) _))
  rw [sub_mul,one_mul]
  exact A.sub_mem (hv (e r)) (hd r)

theorem group_trans (hp : Fits (Trans e l k i) P) :
    eval₂ f (Option.elim' D v) ((1-X none) * rename some P) ∈ A :=
  group_local A f v D hc hv hd (trans_has_factor hp)

end
end Erdos366.Edge
