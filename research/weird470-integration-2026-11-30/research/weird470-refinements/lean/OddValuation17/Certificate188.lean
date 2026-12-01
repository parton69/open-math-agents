import OddValuation17.Certificate187

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1504 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 149 D) D)) D) D) (E (J 175 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 207 D) D)) (E (J 223 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 225 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 407 D) D)) D) (E (J 617 D) D)) D) D) (E (J 5877 D) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 387 D) D)) D) (E (J 507 D) D)) D) D) (E (J 1063 D) D)) (E (J 1787 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1504 : (State.search 2233 2880 53 4).Closed :=
  checkCertificate_sound cert_chunk1504 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1505 : Certificate := (P (P (P (P (P (P (S (State.search 77 96 35 5) chunk1502) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 2387 3072 53 4) chunk1503) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 423 D) D)) D) (E (J 567 D) D)) D) D) (E (J 1365 D) D)) (E (J 2847 D) D))) D)) D) (E (J 79 (P (P (P (P (P D (E (J 813 D) D)) D) D) (E (J 2351 D) D)) D)) D)) (E (J 87 (P (P D D) (E (J 8349 D) D))) D)) D) (E (J 113 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2233 2880 53 4) chunk1504) D) D) (E (J 81 (P (P (P (P D (E (J 987 D) D)) D) D) (E (J 4803 D) D))) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) (E (J 151 D) D)) D) D) (E (J 671 D) (E (J 2075 D) D))) (E (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 2937 D) D)) D))) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 (P D (E (J 40447 D) D))) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 627 D) D)) (E (J 2073 D) D))) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1505 : (State.search 77 96 23 5).Closed :=
  checkCertificate_sound cert_chunk1505 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1506 : Certificate := (E (J 13 (P (P (P (P (S (State.search 77 96 23 5) chunk1505) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P D (E (J 257 D) D)) D) (E (J 305 D) D)) D) D) (E (J 445 D) D)) (E (J 537 D) D)) D) (E (J 969 D) D)) D) D)) (E (J 75 D) (E (J 75 D) D)))) (E (J 99 D) (E (J 147 D) (E (J 151 D) D)))) D)) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 79 D) D)) D)) D) (E (P (P (P D (E (J 99 D) D)) (E (J 111 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P D D) (E (J 205 D) D)) (E (J 265 D) D)) D) (E (J 849 D) D))) D)) (E (J 37 (P (P (P (P D D) (E (J 369 D) D)) (E (J 627 D) D)) D)) D)) D) D) (E (J 57 D) D)) D) (E (J 119 D) (E (J 175 D) D))) (E (J 409 D) D))) (E (J 15 (P (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 129 D) D)) (E (J 569 D) D))) (E (J 15 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1506 : (State.power 7 8 11 1 5).Closed :=
  checkCertificate_sound cert_chunk1506 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1507 : Certificate := (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P D (E (J 67 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P D (E (J 81 D) D)) D) (E (J 95 D) D)) (E (J 107 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 189 D) D)) (E (J 239 D) D)) D) (E (J 635 D) D)) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1507 : (State.search 49 57 23 6).Closed :=
  checkCertificate_sound cert_chunk1507 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1508 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P (P D (E (J 105 D) D)) D) D)) (E (P (P (P D (E (J 119 D) D)) D) (E (J 157 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 265 D) D)) (E (J 377 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 137 D) D)) D) D)) (E (P (P (P D (E (J 163 D) D)) D) (E (J 239 D) D)) D)) D) (E (J 39 (P (P (P (P (P D D) (E (J 281 D) D)) D) (E (J 625 D) D)) (E (J 2037 D) D))) D)) D) D) (E (J 49 (P D D)) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 49 (P D D)) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 91 D) D)) (E (J 113 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1508 : (State.search 931 1140 23 5).Closed :=
  checkCertificate_sound cert_chunk1508 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1509 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 133 D) D)) D) (E (J 179 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 285 D) D)) D) D)) (E (P (P (P (P D D) (E (J 417 D) D)) D) (E (J 2187 D) D)) D)) D) (E (J 47 (P D D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 741 D) D)) D) D)) (E (J 45 (P (P D D) (E (J 4161 D) D))) D)) D) (E (J 51 D) D)) D) D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 63 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 97 D) D)) D) D) (E (J 199 D) D)) (E (J 351 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1509 : (State.search 833 1026 23 5).Closed :=
  checkCertificate_sound cert_chunk1509 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1510 : Certificate := (P (P (P (P (P (S (State.search 49 57 23 6) chunk1507) D) (E (P (S (State.search 931 1140 23 5) chunk1508) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (P (S (State.search 833 1026 23 5) chunk1509) D) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 199 D) D)) (E (J 255 D) D)) D) (E (J 749 D) D))) (E (J 37 D) D))) (E (P (P (P D (E (J 29 D) D)) D) (E (J 39 D) D)) D))) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 65 D) D)) D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 129 D) D)) (E (J 153 D) D)) D) (E (J 253 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) (E (J 181 D) D)) (E (J 229 D) D)) D) (E (J 563 D) D)) D)) D)) D) D) (E (J 49 (P D D)) (E (J 55 D) D))) D) (E (J 89 D) (E (J 117 D) D))) (E (J 191 D) (E (J 519 D) D)))) (E (J 17 (P (P (P (P D D) (E (J 69 D) D)) D) (E (J 179 D) D))) (E (J 17 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1510 : (State.search 49 57 13 6).Closed :=
  checkCertificate_sound cert_chunk1510 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1511 : Certificate := (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 119 D) D)) (E (J 159 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 27 (P (P D (E (J 401 D) D)) (E (J 3043 D) D))) D)) D) (E (J 37 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P D (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 115 D) D)) (E (J 371 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 75 D) D)) D) D) (E (J 227 D) D)) D)) (E (J 23 D) D))) D) (E (P (P (P (P (P D (E (P D (E (J 39 D) D)) D)) D) (E (J 15 (P (P D (E (J 121 D) D)) (E (J 429 D) D))) D)) (E (J 19 (P D D)) D)) D) (E (P (P D (E (J 19 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1511 : (State.power 1 1 7 3 6).Closed :=
  checkCertificate_sound cert_chunk1511 _ (by decide +kernel)

end OddValuation17
