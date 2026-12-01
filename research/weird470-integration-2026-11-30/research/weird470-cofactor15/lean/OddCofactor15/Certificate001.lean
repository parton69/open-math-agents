import OddCofactor15.Certificate000
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk8 : Certificate := (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) (E (J 63 D) D))) D) (E (J 69 D) (E (J 71 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 91 D) (E (J 99 D) (E (J 99 D) D)))) D) D) (E (J 173 D) (E (J 211 D) (E (J 213 D) D)))) (E (J 279 D) (E (J 411 D) (E (J 417 D) D)))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 79 D) D)) (E (J 85 D) (E (J 91 D) D))) D) (E (J 111 D) (E (J 121 D) D))) D) D) (E (J 255 D) (E (J 343 D) D))) (E (J 563 D) (E (J 1605 D) D)))) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 111 D) D)) D) D) (E (J 259 D) D)) (E (J 591 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : (State.power 91 112 23 1 2).Closed :=
  checkCertificate_sound cert_chunk8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk9 : Certificate := (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) D) D) (E (J 129 D) (E (J 137 D) D))) D) (E (J 173 D) (E (J 191 D) D))) (E (J 215 D) (E (J 245 D) D))) D) (E (J 479 D) (E (J 729 D) (E (J 739 D) D)))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) (E (J 135 D) D)) D) D) (E (J 197 D) D)) D) (E (J 319 D) (E (J 383 D) D))) (E (J 493 D) (E (J 693 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 333 D) D)) (E (J 529 D) D)) D)) (E (J 37 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : (State.power 91 112 19 1 2).Closed :=
  checkCertificate_sound cert_chunk9 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk10 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 111 D) (E (J 115 D) D))) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 239 D) (E (J 259 D) D))) D) D) (E (J 545 D) (E (J 721 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 177 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 355 D) D)) D) D) (E (J 1075 D) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1355 D) D)) D)) (E (J 49 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : (State.power 91 112 17 1 2).Closed :=
  checkCertificate_sound cert_chunk10 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk11 : Certificate := (P (P (P (P (P (P D (E (P (P D (E D (E (J 43 D) D))) D) (E (P (P D (E (J 43 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 65 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) (E (J 57 D) D))) (E (J 59 D) (E (J 63 D) D))) D) (E (J 71 D) (E (J 75 D) D))) D) D) (E (J 111 D) (E (J 125 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : (State.search 1183 1464 27 3).Closed :=
  checkCertificate_sound cert_chunk11 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk12 : Certificate := (P (P (P (P (S (State.search 1183 1464 27 3) chunk11) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) (E (J 95 D) D))) D) (E (J 111 D) (E (J 117 D) D))) (E (J 125 D) (E (J 137 D) D))) D) (E (J 187 D) (E (J 215 D) D))) D) D) (E (J 3921 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 163 D) D)) D) (E (J 283 D) D)) D) D)) D))) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 451 D) (E (J 563 D) D))) D) (E (J 3565 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 261 D) D)) D) D) (E (J 513 D) D)) D) D)) (E (J 47 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : (State.search 1183 1464 19 3).Closed :=
  checkCertificate_sound cert_chunk12 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk13 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 115 D) D)) (E (J 133 D) D)) D) (E (J 203 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 557 D) D)) D)) (E (J 47 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : (State.search 15379 19040 19 3).Closed :=
  checkCertificate_sound cert_chunk13 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk14 : Certificate := (E (P (P (S (State.search 1183 1464 19 3) chunk12) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) (E (J 293 D) D)) D) (E (J 385 D) D)) D) D) (E (J 873 D) D)) (E (J 1673 D) D)) D)) (E (J 69 (P (P (P D D) (E (J 1863 D) D)) (E (J 6409 D) D))) (E (J 71 D) D)))) D) (E (P (P (S (State.search 15379 19040 19 3) chunk13) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1381 D) D)) (E (J 5633 D) D))) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 31 D) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : (State.power 7 8 13 2 3).Closed :=
  checkCertificate_sound cert_chunk14 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk15 : Certificate := (P (P (P (S (State.search 7 8 19 4) chunk5) (E (S (State.search 119 144 19 3) chunk6) (E (S (State.search 2023 2456 19 3) chunk7) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) D)) D) D) (E (J 51 D) D)) (E (J 59 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) (E (J 95 D) D)) (E (J 119 D) D)) D) D)) (E (J 23 D) D))) (E (P D (E (J 23 D) D)) D))))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 47 (P D D)) D)) D) D) (E (P (P (P D (E (J 49 D) D)) D) D) D)))) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) D) (E (J 51 D) (E (J 53 D) D))) D) D) (E (J 69 D) (E (J 75 D) (E (J 75 D) D)))) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 75 D) (E (J 81 D) D))) (E (P (P (P (P (P D D) (E (J 55 D) D)) D) D) (E (J 75 D) D)) D)))) D) D) (S (State.power 91 112 23 1 2) chunk8)) D) (S (State.power 91 112 19 1 2) chunk9)) (S (State.power 91 112 17 1 2) chunk10)) D) (S (State.power 7 8 13 2 3) chunk14)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : (State.search 7 8 13 4).Closed :=
  checkCertificate_sound cert_chunk15 _ (by decide +kernel)

end OddCofactor15
