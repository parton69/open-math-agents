import OddValuation17.Certificate001

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk16 : Certificate := (P (P (P (P (P (P D (E (P (P D D) (E (J 35 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) (E (J 41 D) D))) D) D) (E (J 51 D) (E (J 55 D) D))) (E (J 59 D) (E (J 63 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 57 D) D)) (E (J 65 D) D)) D) D) (E (P D D) D)))) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 57 D) D))) D) (E (J 63 D) (E (J 67 D) D))) D) D) (E (J 95 D) (E (J 105 D) D))) (E (J 119 D) (E (J 139 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 127 D) D)) (E (J 175 D) D)) D) D)) (E (J 23 (P (P (P D (E (J 179 D) D)) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : (State.search 34391 41760 19 3).Closed :=
  checkCertificate_sound cert_chunk16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk17 : Certificate := (E (P (P (P (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) (E (J 37 D) D)))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 37 D) D)) D)))) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) (E (J 41 D) (E (J 41 D) D)))) D) D) (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) (E (J 57 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) (E (J 45 D) D))) D) D) (E (J 57 D) (E (J 59 D) D))) (E (J 65 D) (E (J 69 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 57 D) D)) (E (J 65 D) D)) D) D) D)))) D) (S (State.power 2023 2456 19 1 2) chunk15)) (E (S (State.search 34391 41760 19 3) chunk16) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) D)) D) D) (E (J 51 D) D)) (E (J 59 D) D)) D) D) (E (P (P D D) D) D))) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) (E (J 95 D) D)) (E (J 119 D) D)) D) D)) (E (J 23 (P (P (P (P D (E (J 127 D) D)) (E (J 175 D) D)) D) D)) D))) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 51 D) D)) (E (J 59 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P D D) (E (J 95 D) D)) (E (J 119 D) D)) D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : (State.power 7 8 17 2 3).Closed :=
  checkCertificate_sound cert_chunk17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk18 : Certificate := (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (J 47 (P D D)) (E (J 49 D) (E (J 49 D) D)))) D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) (E (J 49 D) D))) D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) D))))) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) D) (E (J 51 D) (E (J 53 D) (E (J 53 D) (E (J 53 D) D))))) D) D) (E (J 69 D) (E (J 75 D) (E (J 75 D) (E (J 75 D) D))))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) (E (J 57 D) D)))) D) D) (E (J 75 D) (E (J 81 D) (E (J 81 D) D)))) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 75 D) (E (J 81 D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) (E (J 75 D) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : (State.search 91 112 29 3).Closed :=
  checkCertificate_sound cert_chunk18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk19 : Certificate := (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 81 D) D))) (E (J 85 D) (E (J 91 D) (E (J 91 D) D)))) D) (E (J 111 D) (E (J 121 D) (E (J 121 D) D)))) D) D) (E (J 255 D) (E (J 343 D) (E (J 347 D) D)))) (E (J 563 D) (E (J 1605 D) (E (J 1715 D) D))))) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 91 D) D))) D) (E (J 111 D) (E (J 121 D) D))) D) D) (E (J 259 D) (E (J 351 D) D))) (E (J 591 D) (E (J 1837 D) D)))) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 111 D) D)) D) D) (E (J 259 D) D)) (E (J 591 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : (State.power 91 112 23 2 2).Closed :=
  checkCertificate_sound cert_chunk19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk20 : Certificate := (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) (E (J 81 D) D))) (E (J 81 D) (E (J 83 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) (E (J 107 D) (E (J 111 D) D))) D) D) (E (J 135 D) (E (J 141 D) D))) D) D) (E (J 197 D) (E (J 215 D) D))) D) (E (J 319 D) (E (J 383 D) (E (J 385 D) D)))) (E (J 493 D) (E (J 693 D) (E (J 699 D) D)))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) (E (J 143 D) D))) D) D) (E (J 203 D) (E (J 223 D) D))) D) (E (J 333 D) (E (J 405 D) D))) (E (J 529 D) (E (J 765 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 335 D) D)) (E (J 531 D) D)) D)) (E (J 37 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : (State.power 91 112 19 2 2).Closed :=
  checkCertificate_sound cert_chunk20 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk21 : Certificate := (P (P (P (P (P (S (State.search 91 112 29 3) chunk18) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) (E (J 63 D) (E (J 63 D) D)))) D) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) (E (J 75 D) (E (J 77 D) (E (J 77 D) D)))) D) (E (J 91 D) (E (J 99 D) (E (J 99 D) (E (J 99 D) D))))) D) D) (E (J 173 D) (E (J 211 D) (E (J 213 D) (E (J 213 D) D))))) (E (J 279 D) (E (J 411 D) (E (J 417 D) (E (J 417 D) D))))) D)) (S (State.power 91 112 23 2 2) chunk19))) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) (E (J 73 D) (E (J 73 D) D)))) D) D) (E (J 79 D) (E (J 81 D) (E (J 81 D) D)))) (E (J 83 D) (E (J 85 D) (E (J 85 D) D)))) D) D) (E (J 99 D) (E (J 103 D) (E (J 103 D) D)))) D) D) (E (J 129 D) (E (J 137 D) (E (J 137 D) D)))) D) (E (J 173 D) (E (J 191 D) (E (J 191 D) D)))) (E (J 215 D) (E (J 245 D) (E (J 245 D) D)))) D) (E (J 479 D) (E (J 729 D) (E (J 739 D) (E (J 739 D) D))))) D)) (S (State.power 91 112 19 2 2) chunk20)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : (State.search 91 112 19 3).Closed :=
  checkCertificate_sound cert_chunk21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk22 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) (E (J 343 D) D))) (E (J 381 D) (E (J 427 D) D))) D) D) (E (J 1355 D) (E (J 2573 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 317 D) D)) (E (J 383 D) D)) D) D) (E (J 1375 D) D)) D)) (E (J 49 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : (State.power 91 112 17 3 2).Closed :=
  checkCertificate_sound cert_chunk22 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk23 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) (E (J 93 D) (E (J 93 D) D)))) D) (E (J 97 D) (E (J 99 D) (E (J 99 D) D)))) D) D) (E (J 107 D) (E (J 109 D) (E (J 109 D) D)))) (E (J 111 D) (E (J 115 D) (E (J 115 D) D)))) D) (E (J 123 D) (E (J 127 D) (E (J 127 D) D)))) D) D) (E (J 151 D) (E (J 157 D) (E (J 157 D) D)))) (E (J 165 D) (E (J 173 D) (E (J 173 D) D)))) D) D) (E (J 239 D) (E (J 259 D) (E (J 261 D) D)))) D) D) (E (J 545 D) (E (J 721 D) (E (J 725 D) D)))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 103 D) D))) D) (E (J 107 D) (E (J 107 D) D))) D) D) D) (E (J 117 D) (E (J 119 D) D))) D) D) (E (J 131 D) (E (J 133 D) D))) D) (E (J 141 D) (E (J 145 D) D))) D) D) (E (J 165 D) (E (J 171 D) D))) (E (J 177 D) (E (J 183 D) D))) D) (E (J 207 D) (E (J 217 D) D))) D) D) (E (J 297 D) (E (J 323 D) D))) (E (J 355 D) (E (J 395 D) D))) D) D) (E (J 1075 D) (E (J 1723 D) D))) D)) (S (State.power 91 112 17 3 2) chunk22)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : (State.power 91 112 17 1 2).Closed :=
  checkCertificate_sound cert_chunk23 _ (by decide +kernel)

end OddValuation17
