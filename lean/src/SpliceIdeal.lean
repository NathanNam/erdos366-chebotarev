import SpliceLimit

/-! Identify the cuts with the previous ideal-matrix interface whenever
the two order profiles agree. This does not assume any determinant bound. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open GainLink NumberField Filter
open scoped Topology
namespace Net
variable {A : System K n} {L : Type} [Fintype L]

theorem on_profiles {Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ}
    (h : A.UnitCuts x y c d allPieces label (goal allPieces n) Y)
    (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) :
    ∀ e : Active (finalOrders A.scalars n g u) k ≃ Active (fun i => A.raw i g u) k,
      Built ((observer (Y τ) x y c d g τ).submatrix (fun i => (e i).val)
        (fun j : Active (finalOrders A.scalars n g u) k => j.val)) := by
  rw [scalars_eq A g u hu,raw_eq A g u hu]
  exact (h τ (g,⟨u,hu⟩) k).2

theorem ideal (D : Inputs x y (Coord n A.S) A.S L n)
    (hq : counts D.marked = A.raw) (hf : D.scalar = A.scalars)
    {Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ}
    (h : A.UnitCuts x y D.flag.c D.flag.d allPieces label (goal allPieces n) Y) :
    D.Ideal (fun τ i j => Y τ i j) := by
  intro g m hm k _ τ
  have hh := on_profiles h τ g (D.mesh.z m) (D.left_pos m hm) (k+1)
  rw [← hq,← hf] at hh
  exact hh (D.pair g (D.mesh.z m) (D.left_pos m hm) (k+1) (Nat.succ_pos _))

theorem attached (D : Inputs x y (Coord n A.S) A.S L n)
    (hq : counts D.marked = A.raw) (hf : D.scalar = A.scalars)
    (h : A.Approximated x y D.flag.c D.flag.d) :
    ∃ F : ℕ → D.Plans, D.Factors F := by
  obtain ⟨F,Y,hf₀,hY,hb⟩ := h
  have hi := ideal D hq hf hb
  have aux (q : Coord n A.S → Profile (Aut K)) (f : A.S → Profile (Aut K))
      (h₁ : q = A.raw) (h₂ : f = A.scalars) :
      ∃ G : ℕ → Plan x y n q f,
        (∀ l, (G l).c = D.flag.c) ∧ (∀ l, (G l).d = D.flag.d) ∧
        (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((G l).old i j)) atTop (𝓝 (Y τ i j))) := by
    subst q f
    exact ⟨F,fun l => (hf₀ l).1,fun l => (hf₀ l).2.1,hY⟩
  obtain ⟨G,hc,hd,ht⟩ := aux _ _ hq hf
  exact ⟨G,Inputs.factor_of_ideal (F:=G) hc hd ht hi⟩

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.on_profiles
#print axioms Net.ideal
#print axioms Net.attached
