import B57Base
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype ι]
variable {κ : Type}
variable (x : κ → ℕ → n → ℂ) (μ : ℕ → n → ℂ) (key : ℕ → n → ι)
  (hk : ∀ j, Function.Injective (key j))


/-- Local input and noise use the suffix length as index. The phase
is read from the incoming edge b.e, separately from the noise key. -/
def signals : List (Link ι n) → List (SignalNode ι κ n)
  | [] => []
  | b :: bs =>
    ⟨b.G,b.K,b.U,b.L,b.gp,b.ks,b.pd,b.gu,b.gl,
      fun s => x s bs.length - μ bs.length, key bs.length, hk bs.length, b.e⟩ ::
    signals bs

variable (ρ : ι → ℝ) (bs : List (Link ι n))
variable (s : κ) (w : ι → ℂ)

include hk in
theorem signal_nodes :
    loadNodes (nodes (family ρ (signals x μ key hk bs) s)) w =
      circuit ρ ((fun j => x s j + w ∘ key j) - μ) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [signals,family,List.map_cons,nodes,List.map_cons,loadNodes,List.map_cons,circuit]
    refine congrArg₂ List.cons ?_ ih
    rw [show ((fun j => x s j + w ∘ key j) - μ) bs.length =
        (x s bs.length - μ bs.length) + w ∘ key bs.length from by
      rw [Pi.sub_apply, add_sub_right_comm]]
    exact load_from_factors (rotateRow ρ b.e) b.gp b.ks b.pd b.gu b.gl
      (x s bs.length - μ bs.length) (key bs.length) w

variable (T : Matrix n n ℂ) (e k : n → ι) (z : ι → ℂ)

theorem signal_state :
    state ρ T bs e μ z (fun j => x s j + w ∘ key j) (w ∘ k) =
      target (T *ᵥ (w ∘ k)) (loadNodes (nodes (family ρ (signals x μ key hk bs) s)) w)
        (rotateRow ρ e) z := by
  rw [state,signal_nodes]

/-- At T = tail p the right side is the ideal score used for averaging. -/
theorem signal_energy :
    let d := state ρ T bs e μ z (fun j => x s j + w ∘ key j) (w ∘ k)
    Q d.X d.W = energy T k (family ρ (signals x μ key hk bs)) (rotateRow ρ e) z s w := by
  dsimp only
  rw [signal_state x μ key hk ρ bs s w T e k z]
  rfl

end
end Erdos366.Head

