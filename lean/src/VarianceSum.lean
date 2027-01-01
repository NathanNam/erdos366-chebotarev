import VarianceDef

/-! Integrate the square discrepancy of a single packet exactly on its
own frequency mesh, with the same dyadic shares as the dispersion. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem R2_mesh {G : Type} [Fintype G] {D : Mesh} {q : Profile G} (hq : D.Step q) :
    R2 q = ∑ g : G, ∑ m ∈ range D.N, (q g (D.z m):ℝ)^2 * (1/D.z m - 1/D.z (m+1)) := by
  unfold R2
  refine sum_congr rfl fun g _ => ?_
  exact (step_integral D (fun u => (q g u:ℝ)^2)
    (fun m hm u hu => by rw [hq.on_cell g m hm u hu])
    (fun u hu hz => by simp [hq.off_grid g u hu hz])).2

variable {K P S L : Type} [Field K] [NumberField K]
  [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

theorem variance_sum (D : Inputs x y P S L n) (i : P) :
    (∑ l, R2 (indicator D.marked i l) / ((2:ℝ)^D.depth l)⁻¹) - R2 (counts D.marked i) =
      ∑ g : Aut K, ∑ m ∈ range D.mesh.N,
        variance D i g (D.mesh.z m) * (1/D.mesh.z m - 1/D.mesh.z (m+1)) := by
  rw [R2_mesh (D.step i)]
  simp_rw [fun l => R2_mesh (D.leafStep i l),sum_div]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [variance,sub_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms R2_mesh
#print axioms variance_sum
