import E57Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Linarith

namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MvPolynomial
variable {ι n R : Type} [CommRing R]

/-- Rescaled Gauss score of a monomial, trivial on nonzero constants. -/
def weight (w : ι → ℝ) (m : ι →₀ ℕ) : ℝ := m.sum fun j a => (a : ℝ) * w j

def Above (w : ι → ℝ) (A : ℝ) (P : MvPolynomial ι R) : Prop :=
  Fits (fun m => A ≤ weight w m) P

theorem weight_single (w : ι → ℝ) (j : ι) : weight w (Finsupp.single j 1) = w j := by
  rw [weight,Finsupp.sum_single_index (by simp),Nat.cast_one,one_mul]

theorem weight_add (w : ι → ℝ) (m u : ι →₀ ℕ) :
    weight w (m + u) = weight w m + weight w u := by
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Nat.cast_add,add_mul])

theorem weight_mono {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) : Monotone (weight w) := by
  intro m u h
  obtain ⟨v,rfl⟩ := exists_add_of_le h
  rw [weight_add]
  exact le_add_of_nonneg_right (Finsupp.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j))

theorem weight_some (w : ι → ℝ) (d : ℝ) (m : ι →₀ ℕ) :
    weight (Option.elim' (-d) w) (Finsupp.mapDomain some m) = weight w m := by
  rw [weight,Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by rw [Nat.cast_add,add_mul])]
  rfl

/-- In (1 − D)P the variable D can cost d at most once. -/
theorem score_gate {w : ι → ℝ} {A d : ℝ} {P : MvPolynomial ι R}
    (hd : 0 ≤ d) (hp : Above w A P) :
    Above (Option.elim' (-d) w) (A-d) ((1-X none) * rename some P) := by
  classical
  have h : Above (Option.elim' (-d) w) A (rename some P) := by
    intro m hm
    rw [support_rename_of_injective (Option.some_injective ι)] at hm
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
    rw [weight_some]
    exact hp u hu
  intro m hm
  rw [sub_mul,one_mul] at hm
  rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h₁ | h₂
  · exact (sub_le_self A hd).trans (h m h₁)
  rw [support_X_mul] at h₂
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h₂
  rw [addLeftEmbedding_apply, weight_add, weight_single]
  change A - d ≤ -d + weight (Option.elim' (-d) w) u
  linarith [h u hu]

variable {e : n → ι} {l : n → ℝ} {w : ι → ℝ}
  (hw : ∀ j, 0 ≤ w j)
  (ho : ∀ k r, l k ≤ l r → w (e k) ≤ w (e r))
  {k i : n} {P : MvPolynomial ι R}

include hw ho in
theorem local_weight (hp : Fits (Local e l k) P) : Above w (w (e k)) P := by
  intro m hm
  obtain ⟨r,hk,hu⟩ := hp m hm
  have hl := weight_mono hw hu
  rw [weight_single] at hl
  exact (ho k r hk).trans hl

include hw ho in
theorem trans_weight (hp : Fits (Trans e l k i) P) :
    Above w (max (w (e k)) (w (e i))) P := by
  intro m hm
  rcases hp m hm with ⟨r,hk,hi,_,rfl⟩ | ⟨r,t,hk,hi,hu⟩
  · rw [weight_single]
    exact max_le (ho k r hk) (ho i r hi)
  have hl := weight_mono hw hu
  rw [weight_add,weight_single,weight_single] at hl
  exact (max_le ((ho k r hk).trans (le_add_of_nonneg_right (hw (e t))))
    ((ho i t hi).trans (le_add_of_nonneg_left (hw (e r))))).trans hl

include hw ho in
theorem diagonal_weight {d : ℝ} (hb : ∀ r, d ≤ w (e r))
    (hg : ∀ k r, l k < l r → w (e k) + d ≤ w (e r)) (hp : Fits (Trans e l i i) P) :
    Above w (w (e i) + d) P := by
  intro m hm
  rcases hp m hm with ⟨r,_,_,hs,rfl⟩ | ⟨r,t,hk,_,hu⟩
  · rw [weight_single]
    exact hg i r (hs rfl)
  have hl := weight_mono hw hu
  rw [weight_add,weight_single,weight_single] at hl
  exact (add_le_add (ho i r hk) (hb t)).trans hl

include hw ho in
/-- On the diagonal the strict frequency increase, or a second
factor, absorbs the entire cost of D. -/
theorem score_diagonal {d : ℝ} (hd : 0 ≤ d) (hb : ∀ r, d ≤ w (e r))
    (hg : ∀ k r, l k < l r → w (e k) + d ≤ w (e r)) (hp : Fits (Trans e l i i) P) :
    Above (Option.elim' (-d) w) (w (e i)) (X (some (e i)) + (1-X none) * rename some P) := by
  have h := score_gate hd (diagonal_weight hw ho hb hg hp)
  rw [add_sub_cancel_right] at h
  refine fits_add ?_ h
  intro m hm
  rw [X] at hm
  have he := Finset.mem_singleton.mp (support_monomial_subset hm)
  rw [he,weight_single]
  exact le_rfl

include hw ho in
theorem score_local {d : ℝ} (hd : 0 ≤ d) (hp : Fits (Local e l k) P) :
    Above (Option.elim' (-d) w) (w (e k) - d) ((1-X none) * rename some P) :=
  score_gate hd (local_weight hw ho hp)

include hw ho in
/-- Spectral 4422–4437. Score bound on the full transmission entry,
including its mandatory diagonal term. -/
theorem score_transmission [DecidableEq n] {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ r, d ≤ w (e r)) (hg : ∀ k r, l k < l r → w (e k) + d ≤ w (e r))
    (hp : Fits (Trans e l k i) P) :
    Above (Option.elim' (-d) w)
      (if k = i then w (e i) else max (w (e k)) (w (e i)) - d)
      ((if k = i then X (some (e i)) else 0) + (1-X none) * rename some P) := by
  by_cases h : k = i
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact score_diagonal hw ho hd hb hg hp
  rw [ite_eq_right h, ite_eq_right h, zero_add]
  exact score_gate hd (trans_weight hw ho hp)

theorem column_upper [Fintype n] (f : n → ℝ) : ∃ B : ℝ, ∀ i, f i ≤ B := by
  by_cases hn : (Finset.univ : Finset n).Nonempty
  · obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ f hn
    exact ⟨f p,fun i => hp i (Finset.mem_univ i)⟩
  exact ⟨0,fun i => (hn ⟨i,Finset.mem_univ i⟩).elim⟩

/-- Spectral 3542–3551 and 4422–4437. With fixed shifts the threshold
precedes the input polynomials. For a positive edge j, t_{j-1} − t_j = S.
Take d = κ M and shift r = κ ρ_{jr}. -/
theorem score_threshold [Fintype n] [DecidableEq n]
    (e : n → ι) (l shift : n → ℝ) (hl : ∀ i, 0 < l i) (hi : Function.Injective l)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ T : ℝ, 0 < T ∧ ∀ S ≥ T, ∀ w : ι → ℝ, (∀ j, 0 ≤ w j) →
      (∀ r, w (e r) = S * l r + shift r) →
      (∀ r, 0 < S * l r / 2 ∧ S * l r / 2 ≤ w (e r) - d) ∧
      (∀ (k i : n) (A : MvPolynomial ι R), Fits (Trans e l k i) A →
        Above (Option.elim' (-d) w)
          (if k = i then w (e i) else max (w (e k)) (w (e i)) - d)
          ((if k = i then X (some (e i)) else 0) + (1-X none) * rename some A)) ∧
      (∀ (k : n) (B : MvPolynomial ι R), Fits (Local e l k) B →
        Above (Option.elim' (-d) w) (S * l k / 2) ((1-X none) * rename some B)) := by
  obtain ⟨U,hU⟩ := column_upper fun i => 2*(d - shift i) / l i
  obtain ⟨V,hV⟩ := column_upper fun x : n × n =>
    (shift x.1 + d - shift x.2) / (l x.2 - l x.1)
  refine ⟨max 1 (max U V),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro S hS w hw hw'
  obtain ⟨hs,hU',hV'⟩ := (show 1 ≤ S ∧ U ≤ S ∧ V ≤ S by
    simpa only [max_le_iff] using hS)
  have hbase (r : n) : 0 < S * l r / 2 ∧ S * l r / 2 ≤ w (e r) - d := by
    have h := (div_le_iff₀ (hl r)).mp ((hU r).trans hU')
    rw [hw']
    exact ⟨half_pos (mul_pos (zero_lt_one.trans_le hs) (hl r)), by linarith⟩
  have hg (k r : n) (h : l k < l r) : w (e k) + d ≤ w (e r) := by
    have hh : shift k + d - shift r ≤ S * (l r - l k) :=
      (div_le_iff₀ (sub_pos.mpr h)).mp ((hV (k,r)).trans hV')
    rw [hw',hw']
    linarith
  have ho (k r : n) (h : l k ≤ l r) : w (e k) ≤ w (e r) := by
    rcases lt_or_eq_of_le h with h | h
    · exact (le_add_of_nonneg_right hd).trans (hg k r h)
    rw [hi h]
  have hb (r : n) : d ≤ w (e r) :=
    sub_nonneg.mp ((hbase r).1.le.trans (hbase r).2)
  refine ⟨hbase,fun _ _ _ ha => score_transmission hw ho hd hb hg ha,?_⟩
  intro k B hB m hm
  exact (hbase k).2.trans (score_local hw ho hd hB m hm)

end
end Erdos366.Edge
