import AA19Family

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

/-- The optional extra pattern ensures the incidence family is nonempty
even for a label on the empty band. As a set of pairs, it cannot duplicate
a pattern already present. The color permits arbitrary finite refinements. -/
structure Cell (A : Family p β) (pad : Bool) (γ : Type) where
  val : Set (ℤ × β)
  color : γ
  hit : (∃ u ∈ base p, pattern A u = val) ∨
    (pad = true ∧ val = ({0} : Set ℤ) ×ˢ univ)

variable {A : Family p β} {pad : Bool}

theorem cell_ext {i j : Cell A pad γ} (hv : i.val = j.val) (hc : i.color = j.color) :
    i = j := by
  cases i; cases j; simp_all

theorem in_window {T : Finset ℤ} (ht : 0 ∈ T)
    (hs : ∀ u ∈ base p, ∀ z ∈ pattern A u, z.1 ∈ T) (i : Cell A pad γ) :
    i.val ⊆ (T : Set ℤ) ×ˢ univ := by
  intro z hz
  refine ⟨?_,mem_univ _⟩
  rcases i.hit with ⟨u,hu,he⟩|⟨_,he⟩
  · exact hs u hu z (he.symm ▸ hz)
  · rw [he] at hz
    exact (show z.1 = 0 from hz.1).symm ▸ ht

variable [Fintype β]

theorem val_finite (i : Cell A pad γ) : i.val.Finite := by
  obtain ⟨T,ht,hs⟩ := finite_window A
  exact (T.finite_toSet.prod finite_univ).subset (in_window ht hs i)

instance eventType (i : Cell A pad γ) : Fintype i.val := (val_finite i).fintype

instance cellType [Fintype γ] : Fintype (Cell A pad γ) := by
  refine @Fintype.ofFinite _ ?_
  obtain ⟨T,ht,hs⟩ := finite_window A
  let W := ((T : Set ℤ) ×ˢ (univ : Set β)).powerset
  let : Fintype W := (T.finite_toSet.prod (finite_univ (α := β))).powerset.fintype
  let f : Cell A pad γ → W × γ := fun i => (⟨i.val,in_window ht hs i⟩,i.color)
  exact Finite.of_injective f (fun _ _ he => cell_ext
    (congrArg (fun x => x.1.val) he) (congrArg Prod.snd he))

def piece (c : ℝ → γ) (i : Cell A pad γ) : Set ℝ :=
  base p ∩ {u | pattern A u = i.val} ∩ {u | c u = i.color}

theorem band_piece {c : ℝ → γ} (hc : ∀ y, MeasurableSet {u | c u = y})
    (i : Cell A pad γ) : IsBand (piece c i) :=
  ⟨(measurableSet_Ico.inter (measurable_pattern A i.val)).inter (hc i.color),
    ⟨1,one_pos,fun _ h => h.1.1.1⟩,⟨p.val,fun _ h => h.1.1.2.le⟩⟩

omit [Fintype β] in
theorem disjoint_pieces (c : ℝ → γ) {i j : Cell A pad γ} (hne : i ≠ j) :
    Disjoint (piece c i) (piece c j) := by
  refine Set.disjoint_left.mpr fun u hi hj => hne (cell_ext ?_ ?_)
  exact (Eq.symm hi.1.2).trans hj.1.2
  exact (Eq.symm hi.2).trans hj.2

end
end Erdos366.Cells
