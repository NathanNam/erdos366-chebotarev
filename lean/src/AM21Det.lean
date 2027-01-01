import AL21Realize

namespace Erdos366.Leading
open Erdos366.Flag Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E F J K : Type} [Field E] [NormedField F] (g : E →+* F)
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem norm_det (d e : J ≃ K) (A : Matrix K K E) :
    ‖g (A.submatrix e d).det‖ = ‖g A.det‖ := by
  have he : d = e.trans (e.symm.trans d) := by ext; simp
  rw [he]
  change ‖g ((A.submatrix id (e.symm.trans d)).submatrix e e).det‖ = ‖g A.det‖
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute',map_mul,norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans d)) with h|h <;> rw [h] <;> simp

variable (q : J → ℕ) (u : K → ℕ) (d e : J ≃ K)
  (hd : ∀ j, u (d j) = q j) (he : ∀ j, u (e j) = q j)

def restrict (hd : ∀ j, u (d j) = q j) (l : ℕ) : Active q l ≃ Active u l :=
  d.subtypeEquiv (by intro j; simp [hd j])

variable {m : ℕ} (b c : K → Fin m → E)

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem match_level (hd : ∀ j, u (d j) = q j) (l : ℕ) :
    level E q l (b ∘ d) = level E u l b := by
  have h : u ∘ d = q := funext hd
  exact h ▸ level_equiv d u b l

include hd he in
omit [DecidableEq J] [DecidableEq K] in
theorem reindex_change (h : Moves E u b c) (l : ℕ) :
    change E q l (b ∘ d) (c ∘ e) =
      (change E u l b c).submatrix (restrict q u e he l) (restrict q u d hd l) := by
  have hl : level E q l (b ∘ d) = level E q l (c ∘ e) := by
    rw [match_level q u d b hd,match_level q u e c he,h.2.2]
  refine coeff_unique q l _ _ (h.1.comp d d.injective) (change_spec q l _ _ hl) ?_
  intro i
  have a := change_spec u l b c (h.2.2 l) (restrict q u e he l i)
  rw [← Equiv.sum_comp (restrict q u d hd l)] at a
  exact a

include hd he in
theorem norm_multDet (h : Moves E u b c) :
    ‖g (multDet E q (b ∘ d) (c ∘ e))‖ = ‖g (multDet E u b c)‖ := by
  have hq : Finset.univ.sup q = Finset.univ.sup u := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      rw [← hd i]
      exact Finset.le_sup (f := u) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j,rfl⟩ := d.surjective i
      rw [hd]
      exact Finset.le_sup (f := q) (Finset.mem_univ _)
  unfold multDet
  rw [hq,map_prod,map_prod,norm_prod,norm_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [reindex_change q u d e hd he b c h]
  exact norm_det g _ _ _


open scoped Classical
variable {I : Type} (v : I → ℕ) (w : I → Fin m → E)
def listed (q : J → ℕ) (b : J → Fin m → E) (v : I → ℕ) (w : I → Fin m → E) :=
  if h : ∃ e : J ≃ I, ∀ j, v (e j) = q j then multDet E q b (w ∘ h.choose) else 1

theorem align (a : J ≃ K) (f : K ≃ I) (b₀ : J → Fin m → E)
    (ha : ∀ j, u (a j) = q j) (hf : ∀ i, v (f i) = u i)
    (hb : ∀ j, b (a j) = b₀ j) (hc : ∀ i, c i = w (f i)) (h : Moves E u b c) :
    ‖g (multDet E u b c)‖ = ‖g (listed q b₀ v w)‖ := by
  have he : ∃ e : J ≃ I, ∀ j, v (e j) = q j :=
    ⟨a.trans f, fun j => (hf (a j)).trans (ha j)⟩
  rw [listed,dite_eq_left he]
  let e := he.choose.trans f.symm
  have eh (j : J) : u (e j) = q j := by
    rw [← hf,show f (e j) = he.choose j by simp [e]]
    exact he.choose_spec j
  have ce : c ∘ e = w ∘ he.choose := by
    funext j
    change c (e j) = w (he.choose j)
    rw [hc,show f (e j) = he.choose j by simp [e]]
  have hu := norm_multDet g q u a e ha eh b c h
  rw [ce,show b ∘ a = b₀ from funext hb] at hu
  exact hu.symm

end

noncomputable section

set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.GraphLift Erdos366.Layer Erdos366.Cells Erdos366.ManyBlocks
open OAI.NumberTheory.Beal.Jets NumberField Set
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m n : ℕ}
    (A : Family p β) (G : β → Fontaine.Branch p E) (q : β → ℕ)
    (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (Y : Data p E m)
    (v : Fontaine.Branch p E) (x : ℝ) [Fintype β]

theorem match_factor {ι I J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    (t : Layer.Slot p E) (τ : ι → Layer.Slot p E) (r : ι → ℕ)
    (b c : ι → Fin m → E) (Q : J → ℕ) (B : J → Fin m → E)
    (u : I → ℕ) (w : I → Fin m → E) (a : J ≃ Fibre τ t)
    (f : Fibre τ t ≃ I)
    (ha : ∀ j, r (a j).val = Q j) (hf : ∀ z, u (f z) = r z.val)
    (hb : ∀ j, b (a j).val = B j) (hc : ∀ z, c z.val = w (f z)) (h : GraphLift.filtered τ r b c) :
    ‖t.2 (factorAt τ r b c t)‖ = ‖t.2 (listed Q B u w)‖ :=
  align t.2 Q (localQ τ t r) (rowsAt τ t b) (rowsAt τ t c) u w a f B ha hf hb hc (h t)

def sourceDet :=
  listed (oldOrder G q A x v) (before G q pos D A x v) (orders (Y v x)) (coeffs (Y v x))

variable (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    (i : Cell A false γ) (s : ℤ)
local notation "τ₁" => location G q i
local notation "q₁" => countAt q i
local notation "b₁" => outer q pos D i
local notation "S₁" => (s,v)

set_option maxHeartbeats 500000 in
theorem at_source (hv : Valid G q pos D C) (hr : Represents G q Y color C r)
    (hx : x ∈ sourceBand p (piece color i) s) :
    ‖v (factorAt τ₁ q₁ b₁ (C i) S₁)‖ = ‖v (sourceDet A G q pos D Y v x)‖ := by
  let a := slot_labels G q i color s v x hx
  have hm : Matches G q i C r S₁ (Y v x) := by
    obtain ⟨u,hu,hux⟩ := hx
    rw [← hux]
    exact hr i u hu S₁
  obtain ⟨f,hf,hc,_⟩ := hm
  exact match_factor S₁ τ₁ q₁ b₁ (C i) (oldOrder G q A x v) (before G q pos D A x v)
    (orders (Y v x)) (coeffs (Y v x)) a.symm f (fun _ => rfl) hf (fun _ => rfl) hc (hv i)

end
end Erdos366.Leading

