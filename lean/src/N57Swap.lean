import N57Mean
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}
variable {ι : Type} [DecidableEq ι] [Fintype ι] {i : ι} {s : Finset ι}
variable {F : (ι → ℂ) → ℂ} {x : ι → ℂ}

def prodMean (v : α → ℂ) (F : (ι → ℂ) → ℂ) : ℂ :=
  mean (fun a : ι → α => F (v ∘ a))

def blend (s : Finset ι) (x y : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ s then y i else x i

def part (s : Finset ι) (v : α → ℂ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) : ℂ :=
  mean (fun a : ι → α => F (blend s x (v ∘ a)))

theorem part_empty [Nonempty α] : part ∅ v F x = F x := by
  have he (a : ι → α) : blend ∅ x (v ∘ a) = x := by ext; simp [blend]
  simp only [part,he,mean_const]

theorem part_full : part Finset.univ v F x = prodMean v F := by
  have he (a : ι → α) : blend Finset.univ x (v ∘ a) = v ∘ a := by ext; simp [blend]
  simp only [part,he,prodMean]

omit [Fintype α] [Fintype ι] in
theorem swap_twice (i : ι) :
    Function.Involutive (fun p : α × (ι → α) => (p.2 i, Function.update p.2 i p.1)) := by
  rintro ⟨a,f⟩
  simp

theorem resample [Nonempty α] (i : ι) (g : (ι → α) → ℂ) :
    mean g = mean (fun b => mean (fun a => g (Function.update a i b))) := by
  let e := (swap_twice (α := α) i).toPerm _
  have h := Equiv.sum_comp e (fun p => g p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  calc
    mean g = mean (fun _ : α => mean g) := (mean_const _).symm
    _ = _ := by
      unfold mean
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact congrArg (fun y => (Fintype.card α : ℂ)⁻¹ *
        ((Fintype.card (ι → α) : ℂ)⁻¹ * y)) h.symm

end
end Erdos366.Noise
