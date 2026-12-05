// Credits: Plonky3 (https://github.com/Plonky3/Plonky3) (MIT and Apache-2.0 licenses).

use core::arch::wasm32::v128;
use core::mem::transmute;

use crate::{MontyParametersWasm, PackedMontyField31Wasm};

use crate::KoalaBearParameters;

const WIDTH: usize = 4;

impl MontyParametersWasm for KoalaBearParameters {
    const PACKED_P: v128 = unsafe { transmute::<[u32; WIDTH], _>([0x7f000001; WIDTH]) };
    const PACKED_MU: v128 = unsafe { transmute::<[u32; WIDTH], _>([0x81000001; WIDTH]) };
}

pub type PackedKoalaBearWasm = PackedMontyField31Wasm<KoalaBearParameters>;

#[cfg(test)]
mod tests {
    use core::mem::transmute;

    use field::{Field, PrimeCharacteristicRing};
    use rand::rngs::SmallRng;
    use rand::{RngExt, SeedableRng};

    use crate::{KoalaBear, KoalaBearParameters, mul_2exp_neg_n_wasm, mul_2exp_neg_two_adicity_wasm};

    #[test]
    fn mul_2exp_neg_n_matches_scalar() {
        let mut rng = SmallRng::seed_from_u64(0);
        for i in 0..1000 {
            let mut vals: [KoalaBear; 4] = rng.random();
            if i == 0 {
                vals = [KoalaBear::ZERO, KoalaBear::ONE, KoalaBear::NEG_ONE, KoalaBear::TWO];
            }
            let (by_8, by_24a, by_24b): ([KoalaBear; 4], [KoalaBear; 4], [KoalaBear; 4]) = unsafe {
                (
                    transmute(mul_2exp_neg_n_wasm::<KoalaBearParameters, 8>(transmute(vals))),
                    transmute(mul_2exp_neg_n_wasm::<KoalaBearParameters, 24>(transmute(vals))),
                    transmute(mul_2exp_neg_two_adicity_wasm::<KoalaBearParameters, 24, 7>(transmute(vals))),
                )
            };
            let inv_2exp_8 = KoalaBear::new(1 << 8).inverse();
            let inv_2exp_24 = KoalaBear::new(1 << 24).inverse();
            assert_eq!(by_8, vals.map(|v| v * inv_2exp_8));
            assert_eq!(by_24a, vals.map(|v| v * inv_2exp_24));
            assert_eq!(by_24b, vals.map(|v| v * inv_2exp_24));
        }
    }
}
