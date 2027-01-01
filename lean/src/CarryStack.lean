import CarryThree

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {I J : Type} [Fintype I] [Fintype J]

def stack (s : J → Bits K) : Prof K := ∑ j, bit (s j).val

omit [IsGalois ℚ K] in
theorem stack_step (s : J → Bits K) (hs : ∀ j, H.Step (bit (s j).val)) :
    H.Step (stack s) := by
  refine ⟨H.positive,H.increasing,?_,?_⟩
  · intro g i hi u hu
    simp only [stack,Finset.sum_apply]
    exact sum_congr rfl fun j _ => (hs j).on_cell g i hi u hu
  · intro g u hu hn
    simp only [stack,Finset.sum_apply]
    exact sum_eq_zero fun j _ => (hs j).off_grid g u hu hn

theorem stack_size {A : ℝ} (s : J → Bits K)
    (h : ∀ a b : Bits K, pol grid (bit a.val) (bit b.val) ≤ A) :
    grid.value (stack s) ≤ A * (Fintype.card J : ℝ)^2 := by
  have e := val_sum (H:=grid) (fun i : J => bit (s i).val)
    (fun i => (s i).property.1)
  calc
    grid.value (stack s) = ∑ i : J, ∑ j : J,
        pol grid (bit (s j).val) (bit (s i).val) := e
    _ ≤ ∑ _i : J, ∑ _j : J, A :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => h (s j) (s i)))
    _ = A * (Fintype.card J : ℝ)^2 := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      ring

theorem pair_ceiling (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Bits K, pol grid (bit a.val) (bit b.val) ≤ A := by
  let := finite_bits K
  let f : Bits K × Bits K → ℝ := fun z => pol grid (bit z.1.val) (bit z.2.val)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 C,le_max_left _ _,fun a b => ?_⟩
  have hb : f (a,b) ≤ C := hC (Set.mem_range_self (a,b))
  exact hb.trans (le_max_right _ _)

theorem stack_bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {L : Type} [Fintype L] (s : L → Bits K),
      grid.value (stack s) ≤ A * (Fintype.card L:ℝ)^2 := by
  obtain ⟨A,hA,h⟩ := pair_ceiling K
  exact ⟨A,hA,fun {_} _ s => stack_size s h⟩

variable {M : ℕ} {T : Slots K M} {X : ℕ → ℝ} {D : ℕ → Mesh}
theorem stack_limit (h : NullPairs T) (hx : Tendsto X atTop atTop)
    (hX : ∀ n, 192 ≤ X n) (h0 : ∀ n, (D n).z 0 = 1) (h1 : ∀ n, (D n).z (D n).N = X n)
    (v : I → Option (Pulse M)) (hv : ∀ n i, (D n).Step (T.fill (v i) (X n)))
    (s : J → Bits K) (hs : ∀ n j, (D n).Step (bit (s j).val)) :
    Tendsto (fun n => (D n).value (stack s + ∑ i, T.fill (v i) (X n)))
      atTop (𝓝 (grid.value (stack s))) := by
  have hj := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    joint_fill h hx hX h0 h1 (v j) (v i) (fun n => hv n j) (fun n => hv n i)
  have hm := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    mixed_fill h hx hX h0 h1 (v i) (s j).val (fun n => hv n i) (s j).property.1 (fun n => hs n j)
  have hl := ((tendsto_const_nhds (x:=grid.value (stack s))).add hj).add (hm.const_mul 2)
  simp only [sum_const_zero,mul_zero,add_zero] at hl
  have hpair (n : ℕ) (i : I) :
      pol (D n) (T.fill (v i) (X n)) (stack s) =
      ∑ j, pol (D n) (T.fill (v i) (X n)) (bit (s j).val) := by
    rw [pol_comm,stack,(pol_sum univ _ (hs n) (hv n i)).2]
    exact sum_congr rfl (fun j _ => pol_comm _ _ _)
  apply hl.congr'
  filter_upwards with n
  have hw := mesh_value (stack_step s (hs n)) (stack_step s (fun j => (s j).property.1))
    (by rw [h0]; norm_num [grid])
  have hh := val_join 1 (stack_step s (hs n)) (fun i => T.fill (v i) (X n)) (hv n)
  simp only [one_smul,Nat.cast_one,one_pow,one_mul,mul_one,hpair,hw] at hh
  exact hh.symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms stack_bound
#print axioms stack_limit
