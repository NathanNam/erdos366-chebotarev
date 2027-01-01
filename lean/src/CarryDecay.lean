import CarryHyp

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} {T : Slots K M}
  {X : ℕ → ℝ} {D : ℕ → Mesh}
  (h : NullPairs T)
  (hx : Tendsto X atTop atTop)
  (hX : ∀ n, 192 ≤ X n)
  (h0 : ∀ n, (D n).z 0 = 1)
  (h1 : ∀ n, (D n).z (D n).N = X n)
include h hx hX h0 h1

theorem joint_fill (a b : Option (Pulse M))
    (ha : ∀ n, (D n).Step (T.fill a (X n)))
    (hb : ∀ n, (D n).Step (T.fill b (X n))) :
    Tendsto (fun n => pol (D n) (T.fill a (X n)) (T.fill b (X n))) atTop (𝓝 0) := by
  cases a with
  | none => simp only [Slots.fill,Option.elim,pol_zero]; exact tendsto_const_nhds
  | some a =>
    cases b with
    | none =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only [Slots.fill,Option.elim]
      rw [pol_comm]
      exact (pol_zero _ _).symm
    | some b => exact (h X D hx hX h0 h1 a ha).1 b hb

theorem mixed_fill (a : Option (Pulse M)) (s : Aut K → ℝ → Prop)
    (ha : ∀ n, (D n).Step (T.fill a (X n)))
    (hs : grid.Step (bit s)) (hg : ∀ n, (D n).Step (bit s)) :
    Tendsto (fun n => pol (D n) (T.fill a (X n)) (bit s)) atTop (𝓝 0) := by
  cases a with
  | none => simp only [Slots.fill,Option.elim,pol_zero]; exact tendsto_const_nhds
  | some a => exact (h X D hx hX h0 h1 a ha).2 s hs hg

theorem self_fill (a : Option (Pulse M))
    (ha : ∀ n, (D n).Step (T.fill a (X n))) :
    Tendsto (fun n => (D n).value (T.fill a (X n))) atTop (𝓝 0) :=
  (joint_fill h hx hX h0 h1 a a ha ha).congr' (Eventually.of_forall fun n => pol_same (ha n))

theorem join_limit {I : Type} [Fintype I] (v : I → Option (Pulse M))
    (hv : ∀ n i, (D n).Step (T.fill (v i) (X n)))
    (s : Aut K → ℝ → Prop) (hs : grid.Step (bit s)) (hg : ∀ n, (D n).Step (bit s))
    {w : ℝ} (hw : Tendsto (fun n => (D n).value (bit s)) atTop (𝓝 w)) (Z : ℕ) :
    Tendsto (fun n => (D n).value (Z • bit s + ∑ i, T.fill (v i) (X n)))
      atTop (𝓝 ((Z:ℝ)^2 * w)) := by
  have hj := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
    joint_fill h hx hX h0 h1 (v j) (v i) (fun n => hv n j) (fun n => hv n i)
  have hm := tendsto_finsetSum univ fun i _ =>
    mixed_fill h hx hX h0 h1 (v i) s (fun n => hv n i) hs hg
  have hl := (((hw.const_mul ((Z:ℝ)^2)).add hj).add (hm.const_mul (2 * (Z:ℝ))))
  simp only [sum_const_zero,mul_zero,add_zero] at hl
  exact hl.congr' (Eventually.of_forall fun n =>
    (val_join Z (hg n) (fun i => T.fill (v i) (X n)) (hv n)).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms joint_fill
#print axioms mixed_fill
#print axioms self_fill
#print axioms join_limit
