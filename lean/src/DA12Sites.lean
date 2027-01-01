import DA12Windows

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- The extra circle needs no input phases. Its positions are chosen
here, independently of the nominal tilings at the other circles. -/
def Positions {k H : ℕ} (G L : ℝ) (R : Circles k → ℝ)
    (x : Fin H → Fin (k+1) → ℝ) (t : Fin H → ℝ) :=
  (∀ j, 4*G < t j ∧ t j < exp ((exponent k:ℝ)*L^2)) ∧
  (∀ j l, j < l → t j + 4*G < t l) ∧
  Injects G (R none) t ∧
  ∀ j s, ∃ q : ℕ, |t j - (x j s + q*R (some s))| < exp (-(L^2))/50

theorem sites (k : ℕ) {G L : ℝ} (g : exp L = G)
    (hl : 100 ≤ L) (hb : (exponent k:ℝ)+2 ≤ L)
    (hk : (k:ℝ)+1 ≤ G) (hf : (k.factorial:ℝ) ≤ G) :
    ∃ m : Circles k → ℕ, (∀ i, 0 < m i) ∧
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) ∧
      (∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1) ∧
      ∀ R : Circles k → ℝ, (∀ i, |R i - mesh L*m i| ≤ halo L) →
      ∀ H : ℕ, (H:ℝ) ≤ G^4 →
      ∀ x : Fin H → Fin (k+1) → ℝ, (∀ j s, 0 ≤ x j s ∧ x j s < R (some s)) →
      ∃ t, Positions G L R x t := by
  obtain ⟨m,pos,pair,bands,all⟩ := realize k g hl hb hk hf
  refine ⟨m,pos,pair,bands,?_⟩
  intro R near H hH x ph
  have hg : 100 ≤ G := by linarith only [g,hl,add_one_le_exp L]
  have hr : G^6-1 ≤ R none := by
    have a : G^6 ≤ mesh L*m none := (bands none).1
    have b : halo L ≤ 1 := exp_le_one_iff.mpr
      (neg_nonpos.mpr (pow_nonneg (show 0 ≤ L by linarith only [hl]) 3))
    linarith only [a,b,(abs_le.mp (near none)).1]
  let y : Fin H → Circles k → ℝ := fun j i => i.elim (center G j) (x j)
  have hy : ∀ j i, 0 ≤ y j i ∧ y j i < R i := by
    rintro j (_|s)
    · obtain ⟨a,b⟩ := center_room hg hH hr j
      change 0 ≤ center G j ∧ center G j < R none
      constructor <;> linarith only [hg,a,b]
    · exact ph j s
  obtain ⟨t,size,gap,e⟩ := all R near H hH y hy
  refine ⟨t,size,gap,windows hg hH hr ?_,?_⟩
  · intro j
    obtain ⟨q,_,h⟩ := e j none
    exact ⟨q,h.trans_le (by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg L))])⟩
  · intro j s
    obtain ⟨q,_,h⟩ := e j (some s)
    exact ⟨q,h⟩

theorem output_gap {G : ℝ} {H : ℕ} {t : Fin H → ℝ}
    (sep : ∀ i j, i < j → t i+4*G < t j) {i j : Fin H} (hij : i < j)
    {a b : ℝ} (hi : a ≤ G/2) (hj : -(G/2) ≤ b) :
    t i+a+3*G < t j+b := by
  linarith only [sep i j hij,hi,hj]

end
end Erdos366.Phases
