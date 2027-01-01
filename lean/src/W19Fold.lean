import W19Capacity

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {J : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {r s : Type} [Fintype r] [Fintype s] {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable {B : Coeff u (prism p).A X} {F : BProbe J I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}
variable {a : ℝ} (H : Drop.Model B F z n a)

theorem moved_congr (hu : U.FG) (hw : W.FG) (h : U = W) (b : Plane) :
    moved H hu b = moved H hw b := by
  subst W
  rfl

def matrixCut (M : Matrix r s (prism p).A) (b : Plane) :=
  moved H (fg_range (redMatrix p z n M)) b

variable {δ : Type} (C : δ → Matrix s s (prism p).A)
    (A : δ → Matrix s r (prism p).A)

/-- Start at the prescribed probe. Read each pulled-back matrix
constraint on the original input, including duplicate occurrences. -/
def addRows (b : Plane) (G : Probe J I (V r X)) (l : List δ) :=
  l.foldr (fun i Q => Q ⊔ (matrixCut H (C i) b).pull b (actM B (A i))) G

theorem fold_spec (hu : U.FG) (b : Plane) (l : List δ) :
    ∃ T : Submodule (Trunc p z n) (r → Trunc p z n), ∃ ht : T.FG,
      addRows H C A b (moved H hu b) l = moved H ht b ∧
      ∀ y, y ∈ T ↔ y ∈ U ∧ ∀ i ∈ l, redMatrix p z n (A i) y ∈
        LinearMap.range (redMatrix p z n (C i)) := by
  induction l with
  | nil => exact ⟨U,hu,rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨T,ht,he,hm⟩ := ih
    have hc := fg_range (redMatrix p z n (C i))
    have ha := fg_preimage H.ne hc (redMatrix p z n (A i))
    refine ⟨_,fg_meet H.ne ht ha,?_,?_⟩
    · change addRows H C A b (moved H hu b) l ⊔
        (moved H hc b).pull b (actM B (A i)) = _
      rw [he,(from_columns H hc b).pull,(from_columns H ht b).intersection]
    · intro y
      rw [Submodule.mem_inf,hm,Submodule.mem_comap,List.forall_mem_cons]
      tauto

theorem fold_all (hu : U.FG) (hw : W.FG) (b : Plane) (l : List δ) (hl : ∀ i, i ∈ l)
    (h : ∀ y, y ∈ W ↔ ∀ i, redMatrix p z n (A i) y ∈
      LinearMap.range (redMatrix p z n (C i))) :
    addRows H C A b (moved H hu b) l = moved H hu b ⊔ moved H hw b := by
  obtain ⟨T,ht,he,hm⟩ := fold_spec H C A hu b l
  rw [he,← (from_columns H hu b).intersection]
  apply moved_congr
  ext y
  rw [hm,Submodule.mem_inf,h]
  exact and_congr_right fun _ => ⟨fun a i => a i (hl i), fun a i _ => a i⟩

end
end Erdos366.FrameCost
