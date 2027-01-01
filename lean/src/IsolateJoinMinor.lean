import IsolateJoinNet

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

open Chain Volume Finset Interlace Splice
variable [NumberField K] {n : ℕ} {x y c d : K}

theorem read_pad [Fintype I] [Fintype J] (e : I ↪ J)
    (x y c d : K) (g : Aut K) (i : Coord n I) (v : Coord n I → K) :
    readAt x y c d g (columns e n i) (pad (columns e n) v) = readAt x y c d g i v := by
  let a := columns e n
  let fee := fun j => pad a v j * monomials J n d (-y) (-c) x g j (a i)
  have hs : (univ : Finset (Coord n I)).map a ⊆ univ := subset_univ _
  have hz : ∀ j ∈ univ, j ∉ (univ : Finset (Coord n I)).map a → fee j = 0 := by
    intro j _ hj
    have h : j ∉ Set.range a := fun ⟨l,hl⟩ => hj (mem_map.mpr ⟨l,mem_univ _,hl⟩)
    exact (congrArg (· * _) (off_image a v j h)).trans (zero_mul _)
  change (∑ j, fee j) = ∑ j, v j * monomials I n d (-y) (-c) x g j i
  rw [← sum_subset hs hz,sum_map]
  refine sum_congr rfl ?_
  intro j _
  have he := congrFun (include_monomial (x:=d) (y:=-y) (c:=-c) (d:=x) e g j) (a i)
  change monomials J n d (-y) (-c) x g (a j) (a i) = pad a _ (a i) at he
  rw [on_image] at he
  unfold fee
  rw [on_image,he]
  rfl

variable [Fintype J] {f : J → Profile (Aut K)} {q : Q → Profile (Aut K)}
  {old : Q → Coord n J → K} {r : Option J → ℕ}
  {g : Aut K} {u : Freq}

theorem slot_volume (D : Slot x y c d old r q f g u) (σ : K →+* ℂ) {k : ℕ} (hk : 0 < k) :
    let b := fun j => q j g u.val
    let a := finalOrders f n g u.val
    Nonempty (Active a k ≃ Active b k) ∧
      ∀ e : Active a k ≃ Active b k,
        Built ((Component.minor (atLevel b old k) e (fun j => readAt x y c d g j.val)).map σ) := by
  obtain ⟨⟨l⟩,h⟩ := D.valid.volume (g,u) σ k
  obtain ⟨B,hB⟩ := D.input.equiv_active hk
  obtain ⟨A,hA⟩ := (output_support (A:=D.A) (f:=f) D.selected D.target).equiv_active hk
  refine ⟨⟨A.symm.trans (l.trans B)⟩,fun e => ?_⟩
  let m := A.trans (e.trans B.symm)
  have hh := (h m).reorder A A
  convert hh using 1
  ext i j
  obtain ⟨s,rfl⟩ := A.surjective i
  obtain ⟨t,rfl⟩ := A.surjective j
  have hs : e (A s) = B (m s) := (B.apply_symm_apply _).symm
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.map_apply,
    Component.minor,Matrix.of_apply,hs,atLevel,hB,hA,D.matrix_eq _ (hk.trans_le (m s).property),read_pad,label]

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms read_pad
#print axioms slot_volume
