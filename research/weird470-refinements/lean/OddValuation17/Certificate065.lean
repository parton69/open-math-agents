import OddValuation17.Certificate064

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk520 : Certificate := (P (P (P (P (P (P (S (State.search 2431 3024 31 3) chunk517) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 91 D) D))) D) (E (J 113 D) (E (J 123 D) (E (J 123 D) D)))) D) D) (E (J 265 D) (E (J 363 D) (E (J 367 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) (E (J 91 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (J 383 D) (E (J 625 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 131 D) D)) D) D) (E (J 389 D) D)) D)))) D) D) (S (State.power 2431 3024 23 1 2) chunk518)) D) (S (State.power 2431 3024 19 1 2) chunk519))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk520 : (State.search 2431 3024 19 3).Closed :=
  checkCertificate_sound cert_chunk520 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk521 : Certificate := (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D (E D D)) D) (E (J 51 D) (E (J 53 D) D))) (E (P (P D D) (E (J 53 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) (E (J 63 D) D))) (E (J 65 D) (E (J 67 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 91 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) (E (J 107 D) D)) D) (E (J 149 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk521 : (State.search 41327 51576 31 3).Closed :=
  checkCertificate_sound cert_chunk521 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk522 : Certificate := (P (P (P (P (S (State.search 41327 51576 31 3) chunk521) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) (E (J 93 D) D))) D) (E (J 107 D) (E (J 115 D) D))) (E (J 123 D) (E (J 131 D) D))) D) (E (J 179 D) (E (J 205 D) D))) D) D) (E (J 2035 D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) (E (J 123 D) D)) (E (J 143 D) D)) D) (E (J 225 D) D)) D) D)) D))) D) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 137 D) D)) (E (J 147 D) D)) D) D) (E (J 203 (P D D)) D)) D) D) (E (J 395 D) (E (J 479 D) D))) D) (E (J 1687 D) (E (J 15591 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 1391 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk522 : (State.search 41327 51576 23 3).Closed :=
  checkCertificate_sound cert_chunk522 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk523 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 53 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3335 D) D)) D)) D) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 117 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 427 D) D)) D) (E (J 2493 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk523 : (State.search 702559 876960 23 3).Closed :=
  checkCertificate_sound cert_chunk523 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk524 : Certificate := (P (P (P (P (P (P (P D (E D (E (P D (E D (E (P D D) D))) (E (P D (E (P D D) D)) D)))) D) D) (S (State.power 143 168 23 1 3) chunk512)) D) (E (P (P (P (P (S (State.search 2717 3360 29 3) chunk513) D) D) (S (State.power 2717 3360 23 1 2) chunk514)) D) (S (State.power 143 168 19 2 3) chunk516))) (E (S (State.search 2431 3024 19 3) chunk520) (E (P (P (S (State.search 41327 51576 23 3) chunk522) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 271 D) D)) D) D) (E (J 347 D) D)) D) (E (J 441 D) D)) D) D) (E (J 805 D) D)) (E (J 1159 D) D)) D) (E (J 30037 D) D))) (E (J 81 D) (E (J 81 D) D)))) (E (P (P (S (State.search 702559 876960 23 3) chunk523) D) (E (J 67 (P (P (P (P (P (P (P D D) (E (J 481 D) D)) D) D) (E (J 951 D) D)) (E (J 1491 D) D)) D)) (E (J 81 D) D))) (E (P (P (P (P D D) (E (J 41 D) D)) D) (E (J 67 D) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk524 : (State.search 143 168 17 4).Closed :=
  checkCertificate_sound cert_chunk524 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk525 : Certificate := (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 45 D) D))) D) (E (J 49 D) (E (J 51 D) D))) D) D) (E (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 49 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 77 D) (E (J 83 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) (E (J 85 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 89 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk525 : (State.power 1859 2196 23 1 3).Closed :=
  checkCertificate_sound cert_chunk525 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk526 : Certificate := (P (P (P (P (P (P (P D (E (P D (E D (E (J 45 D) D))) (E (P D (E (J 45 D) D)) D))) D) (E (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 53 D) D))) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 69 D) D))) (E (J 71 D) (E (J 75 D) D))) D) (E (J 87 D) (E (J 93 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 95 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (J 77 D) (E (J 81 D) D))) (E (J 85 D) (E (J 89 D) D))) D) (E (J 107 D) (E (J 117 D) D))) D) D) (E (J 241 D) (E (J 319 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) (E (J 93 D) D)) D) (E (J 123 D) D)) D) D) (E (J 333 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk526 : (State.search 35321 43920 29 3).Closed :=
  checkCertificate_sound cert_chunk526 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk527 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) (E (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 151 D) D)) D) D) (E (J 661 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 281 D) D)) D) (E (J 619 D) D)) (E (J 1981 D) D))) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk527 : (State.search 671099 836676 23 3).Closed :=
  checkCertificate_sound cert_chunk527 _ (by decide +kernel)

end OddValuation17
