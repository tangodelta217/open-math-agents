import Mathlib

/-!
# Twenty-four product states on three ququarts
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

Formalization by @tangodelta217. All vectors are expressed in the common
computational basis of the three parties, in the order A, B, C.
The Hermitian product conjugates the first argument. The two-party factor
has 16 independent complex coordinates, including entangled states.
-/

noncomputable section
namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

abbrev Party := Fin 4 → ℂ
abbrev TwoParty := Fin 4 × Fin 4 → ℂ
abbrev Grid := Fin 4 → Fin 4 → Fin 4 → ℂ

def prodVec (a b c : Party) : Grid := fun i j k => a i * b j * c k

def inner3 (s t : Grid) : ℂ :=
  ∑ i, ∑ j, ∑ k, star (s i j k) * t i j k

def splitA (u : Party) (w : TwoParty) : Grid := fun i j k => u i * w (j, k)
def splitB (u : Party) (w : TwoParty) : Grid := fun i j k => u j * w (k, i)
def splitC (u : Party) (w : TwoParty) : Grid := fun i j k => u k * w (i, j)

/-- Product across at least one of A|BC, B|CA and C|AB. -/
def ProductAcrossSomeCut (s : Grid) : Prop :=
  ∃ (u : Party) (w : TwoParty), s = splitA u w ∨ s = splitB u w ∨ s = splitC u w

/-- All product tensors are nonzero and mutually orthogonal.
The only vector in their common orthogonal complement that is product
across any cut is the zero vector. -/
def IsGUPB {n : ℕ} (a b c : Fin n → Party) : Prop :=
  let v := fun i => prodVec (a i) (b i) (c i)
  (∀ i, v i ≠ 0) ∧
  (∀ i j, i ≠ j → inner3 (v i) (v j) = 0) ∧
  (∀ s : Grid, ProductAcrossSomeCut s → (∀ i, inner3 s (v i) = 0) → s = 0)

theorem main : ∃ a b c : Fin 24 → Party, IsGUPB a b c := by
  sorry

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
end
