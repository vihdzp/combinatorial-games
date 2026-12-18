/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.SignExpansion.Simplicity

/-! # Normal functions -/

universe u

public section

namespace SignExpansion

structure IsEmbedding (f : SignExpansion.{u} → SignExpansion.{u}) where
  strictMono : StrictMono f
  monotone_of_val : Monotone (Simplicity.of ∘ f ∘ Simplicity.val)

namespace IsEmbedding
variable {f : SignExpansion → SignExpansion}

theorem of_monotone (hf : Monotone f) (hf' : StrictMono (Simplicity.of ∘ f ∘ Simplicity.val)) :
    IsEmbedding f where
  strictMono {x y} h := by
    apply (hf h.le).lt_of_ne
    
  monotone_of_val := hf'.monotone

theorem monotone  (hf : IsEmbedding f) :
    Monotone f :=
  hf.strictMono.monotone

theorem le_iff_le  (hf : IsEmbedding f) {x y : SignExpansion} :
    f x ≤ f y ↔ x ≤ y :=
  hf.strictMono.le_iff_le

theorem lt_iff_lt  (hf : IsEmbedding f) {x y : SignExpansion} :
    f x < f y ↔ x < y :=
  hf.strictMono.lt_iff_lt

theorem inj  (hf : IsEmbedding f) {x y : SignExpansion} :
    f x = f y ↔ x = y :=
  hf.strictMono.injective.eq_iff



end IsEmbedding

end SignExpansion
end
