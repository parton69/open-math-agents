import OddCofactor15.Certificate023
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk192 : Certificate := (P (P (P (S (State.search 95 120 53 4) chunk191) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 183 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 239 D) D)) D) D) (E (J 317 D) D)) (E (J 361 D) D)) D) (E (J 515 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 449 D) D)) D) (E (J 719 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P D D) (E (J 425 D) D)) D) (E (J 573 D) D)) D) D) (E (J 1395 D) D)) (E (J 2981 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk192 : (State.search 95 120 47 4).Closed :=
  checkCertificate_sound cert_chunk192 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk193 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 203 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 221 D) D)) D) D) (E (J 287 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 271 D) D)) D) D) (E (J 375 D) D)) (E (J 439 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P D D) (E (J 351 D) D)) D) (E (J 447 D) D)) D) D) (E (J 825 D) D)) (E (J 1203 D) D)) D) (E (J 461663 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P D D) (E (J 435 D) D)) D) (E (J 591 D) D)) D) D) (E (J 1503 D) D)) (E (J 3515 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P D (E (J 825 D) D)) D) D) (E (J 2441 D) D)) D)) D)) D) D) (E (J 99 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk193 : (State.power 95 120 43 1 3).Closed :=
  checkCertificate_sound cert_chunk193 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk194 : Certificate := (P (P (P (P (P (S (State.search 95 120 47 4) chunk192) D) (S (State.power 95 120 43 1 3) chunk193)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 263 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 315 D) D)) D) (E (J 387 D) D)) D) D) (E (J 645 D) D)) (E (J 855 D) D)) D) D)) D) D) (E (J 71 (P (P (P (P (P (P (P D D) (E (J 577 D) D)) D) (E (J 885 D) D)) D) D) (E (J 9655 D) D))) D)) (E (J 75 (P (P (P (P (P (P D D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D)) D) D) (E (J 87 (P (P D D) (E (J 9587 D) D))) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 549 D) D)) D) (E (J 823 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P D D) (E (J 695 D) D)) D) (E (J 1199 D) D)) D) D)) D)) D) (E (J 77 (P (P (P (P (P D D) D) (E (J 1645 D) D)) D) (E (J 193203 D) D))) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) (E (J 157 D) D)) D) (E (J 225 D) D)) (E (J 301 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk194 : (State.search 95 120 37 4).Closed :=
  checkCertificate_sound cert_chunk194 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk195 : Certificate := (E (P (P (P (P (P (P (P (P (S (State.search 95 120 37 4) chunk194) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 789 D) D)) D)) (E (J 45 D) D))) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 151 D) D)) (E (J 161 D) D)) D) (E (J 185 D) D)) D) D) (E (J 255 D) D)) (E (J 297 D) D)) D) D) (E (J 677 D) D)) D)) (E (J 51 D) D))) D) D) (E (J 85 (P (P D (E (J 2989 D) D)) D)) (E (J 101 D) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 111 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk195 : (State.power 5 6 19 1 4).Closed :=
  checkCertificate_sound cert_chunk195 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk196 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 229 D) D)) D)) D) (E (P (P (P (P D D) (E (J 283 D) D)) (E (J 317 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 263 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 335 D) D)) (E (J 385 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P D (E (J 391 D) D)) D) D) (E (J 653 D) D)) (E (J 871 D) D)) D) (E (J 3129 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 521 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 473 D) D)) D) D) (E (J 917 D) D)) (E (J 1411 D) D)) D) D)) D) D) (E (J 73 (P (P (P (P D D) (E (J 1491 D) D)) D) D)) D)) (E (J 77 (P (P (P D (E (J 1375 D) D)) D) (E (J 8055 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk196 : (State.search 85 108 53 4).Closed :=
  checkCertificate_sound cert_chunk196 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk197 : Certificate := (P (P (P (P (P (P (S (State.search 85 108 53 4) chunk196) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 1037 D) D)) D) D) D)) (E (J 75 (P (P (P D D) (E (J 1713 D) D)) D)) D)) D) (E (J 79 (P (P D (E (J 2797 D) D)) D)) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 239 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk197 : (State.search 85 108 41 4).Closed :=
  checkCertificate_sound cert_chunk197 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk198 : Certificate := (E (J 19 (P (P (P (P (P (P (P (P (P (P (S (State.search 85 108 41 4) chunk197) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) (E (J 2079 D) D))) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) D) (E (J 257 D) D)) D) D) (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 609 D) D)) D) D) (E (J 5181 D) D))) (E (J 63 D) D))) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1437 D) D)) (E (J 3179 D) D))) (E (J 75 D) D))) D) D) (E (J 175 D) (E (J 259 D) D))) D)) (E (J 21 (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) D) (E (J 75 D) D)) (E (J 89 D) D)) D) D) (E (J 419 D) D))) (E (J 21 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk198 : (State.power 5 6 17 1 4).Closed :=
  checkCertificate_sound cert_chunk198 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk199 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 5 6 29 5) chunk182) D) D) (E (P (P (P (S (State.search 115 144 31 4) chunk189) (E (J 33 (P (P (P (P (S (State.search 3335 4320 43 3) chunk190) (E (J 207 D) D)) D) (E (J 447 D) D)) D)) (E (J 35 D) D))) D) D) (E (P (P (P (P D (E (J 33 (P D D)) D)) (E (J 35 D) D)) D) D) D))) D) (S (State.power 5 6 19 1 4) chunk195)) (S (State.power 5 6 17 1 4) chunk198)) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 271 D) D)) D)) D) (E (P (P (P (P D D) (E (J 351 D) D)) (E (J 407 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P D D) D) (E (J 719 D) D)) (E (J 993 D) D)) D) (E (J 5649 D) D))) D)) (E (J 67 (P (P (P (P (P D D) D) (E (J 1189 D) D)) (E (J 2175 D) D)) D)) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 139 D) D)) D) (E (J 217 D) D)) D) D)) (E (J 37 (P (P D (E (J 595 D) D)) D)) (E (J 37 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk199 : (State.search 5 6 13 5).Closed :=
  checkCertificate_sound cert_chunk199 _ (by decide +kernel)

end OddCofactor15
