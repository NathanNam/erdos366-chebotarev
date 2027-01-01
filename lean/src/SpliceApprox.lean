import SpliceCorrect

/-! Two simultaneous approximations. The first multiplies every row.
The second multiplies scalar columns only, with the opposite log sign. -/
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
variable {A : System K n}

theorem approximants (A : System K n) (r : InfinitePlace K → A.S → ℝ) :
    ∃ (s : ℕ → Coord n A.S → K) (t : ℕ → A.S → K),
      (∀ l i, s l i ≠ 0) ∧ (∀ l j, t l j ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (i j : Coord n A.S),
        Tendsto (fun l => τ (s l i * (A.X i j * Sum.elim (fun _ => (1:K)) (t l) j)))
          atTop (𝓝 (rescale A.X τ (r (InfinitePlace.mk τ.toRingHom)) i j)) := by
  obtain ⟨s,hs,ha⟩ := SymBlock.place_scales
    (fun v : InfinitePlace K => coordsPrice n (r v) 0)
  obtain ⟨t,ht,hb⟩ := SymBlock.place_scales
    (fun (v : InfinitePlace K) (j : A.S) => -r v j)
  refine ⟨s,t,hs,ht,fun τ i j => ?_⟩
  let v := InfinitePlace.mk τ.toRingHom
  have hc : Tendsto (fun l => τ (Sum.elim (fun _ => (1:K)) (t l) j))
      atTop (𝓝 (Real.exp (extras n (r v) j) : ℂ)) := by
    cases j with
    | inl _ => simp [extras]
    | inr j => simpa only [extras,Sum.elim_inr,neg_neg] using hb τ j
  have hp := (ha τ i).mul ((tendsto_const_nhds (x:=τ (A.X i j))).mul hc)
  simp only [map_mul,rescale,Matrix.of_apply,mul_assoc]
  exact hp

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.approximants
