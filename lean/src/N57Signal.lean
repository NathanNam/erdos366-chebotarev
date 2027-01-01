import N57Disk
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)

/-- Data indexed by signal assignments. The incoming phase uses the
next edge. The current noise and the next phase have different keys. -/
structure SignalNode (ι S n : Type) [Fintype n] [DecidableEq n] where
  G : Matrix n n ℂ
  K : Matrix n n ℂ
  U : Matrix n n ℂ
  L : Matrix n n ℂ
  gp : G.PosDef
  ks : K.IsSymm
  pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef
  gu : G = Uᴴ⁻¹ * U⁻¹
  gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K
  a : S → n → ℂ
  key : n → ι
  inj : Function.Injective key
  edge : n → ι

def withSignal (d : SignalNode ι S n) (s : S) : CostNode ι (ι → ℂ) n :=
  ⟨rotateRow ρ d.edge,d.G,d.K,d.U,d.L,d.gp,d.ks,d.pd,d.gu,d.gl,d.a s,d.key,d.inj⟩

variable (l : List (SignalNode ι S n))

def family (s : S) : List (CostNode ι (ι → ℂ) n) :=
  l.map (fun d => withSignal ρ d s)

theorem family_rows (s : S) (d : NoisyNode ι (ι → ℂ) n)
    (hd : d ∈ nodes (family ρ l s)) :
    ∃ e : n → ι, d.node.rot = rotateRow ρ e := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨b.edge,rfl⟩

variable [Fintype S]

/-- The source B at 3433 with d.a s = x(s) - μ. -/
def nodeB (d : SignalNode ι S n) : ℝ :=
  (rmean (fun s => (star (d.a s) ⬝ᵥ d.G *ᵥ d.a s).re -
    (d.a s ⬝ᵥ d.K *ᵥ d.a s).re) + d.G.trace.re) / 2

theorem rmean_add (f g : S → ℝ) :
    rmean (fun s => f s + g s) = rmean f + rmean g := by
  rw [rmean,Finset.sum_add_distrib,mul_add]; rfl

theorem rmean_const [Nonempty S] (c : ℝ) : rmean (fun _ : S => c) = c := by
  have h := mean_real (fun _ : S => (c : ℂ))
  simpa only [mean_const,Complex.ofReal_re] using h.symm

theorem sum_B [Nonempty S] : Bsum (family ρ l) = (l.map nodeB).sum := by
  induction l with
  | nil => simp [Bsum,family,totalCost,rmean_const]
  | cons d l ih =>
    unfold Bsum at *
    simp only [family,List.map_cons,totalCost,Complex.add_re,Complex.sub_re,
      rmean_add,List.sum_cons] at *
    rw [← ih]
    simp only [withSignal,nodeB,rmean_const]
    ring

end
end Erdos366.Noise
