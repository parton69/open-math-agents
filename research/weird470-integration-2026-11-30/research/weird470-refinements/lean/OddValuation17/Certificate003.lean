import OddValuation17.Certificate002

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk24 : Certificate := (P (P (P (P (P D (E (P (P D (E D (E (J 43 D) (E (J 43 D) D)))) D) (E (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (P (P D (E (J 43 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) (E (J 51 D) D)))) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (J 61 D) (E (J 65 D) (E (J 65 D) D)))) D) D) (E (P (P (P (P (P (P (P (P D (E D (E (J 49 D) D))) D) (E (J 53 D) (E (J 55 D) D))) (E (J 55 D) (E (J 57 D) D))) D) (E (J 65 D) (E (J 69 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) D)) D) D) D)))) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) (E (J 51 D) D))) D) (E (J 57 D) (E (J 57 D) (E (J 57 D) D)))) (E (J 59 D) (E (J 63 D) (E (J 63 D) D)))) D) (E (J 71 D) (E (J 75 D) (E (J 75 D) D)))) D) D) (E (J 111 D) (E (J 125 D) (E (J 127 D) D)))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 63 D) D))) (E (J 65 D) (E (J 67 D) D))) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (J 129 D) (E (J 147 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : (State.search 1183 1464 29 3).Closed :=
  checkCertificate_sound cert_chunk24 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk25 : Certificate := (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 65 D) D))) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 91 D) (E (J 95 D) (E (J 95 D) D)))) D) (E (J 111 D) (E (J 117 D) (E (J 117 D) D)))) (E (J 125 D) (E (J 137 D) (E (J 137 D) D)))) D) (E (J 187 D) (E (J 215 D) (E (J 217 D) D)))) D) D) (E (J 3923 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) (E (J 139 D) (E (J 149 D) D))) (E (J 163 D) (E (J 181 D) D))) D) (E (J 283 D) (E (J 355 D) D))) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 165 D) D)) D) (E (J 289 D) D)) D) D)) (E (J 31 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : (State.power 1183 1464 23 1 2).Closed :=
  checkCertificate_sound cert_chunk25 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk26 : Certificate := (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) (E (J 89 D) D))) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) (E (J 107 D) (E (J 109 D) D))) D) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 143 D) (E (J 147 D) D))) (E (J 155 D) (E (J 161 D) D))) D) D) (E (J 217 D) (E (J 235 D) D))) D) D) (E (J 451 D) (E (J 563 D) (E (J 567 D) D)))) D) (E (J 3565 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) (E (J 243 D) D))) (E (J 261 D) (E (J 281 D) D))) D) D) (E (J 513 D) (E (J 625 D) D))) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 235 D) D)) (E (J 271 D) D)) D) D) (E (J 551 D) D)) D) D)) (E (J 47 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : (State.power 1183 1464 19 1 2).Closed :=
  checkCertificate_sound cert_chunk26 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk27 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 337 D) D)) D) D) (E (J 461 D) D)) D) (E (J 639 D) D)) D) D) (E (J 1863 D) D)) (E (J 6411 D) D))) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 359 D) D)) D) D) (E (J 505 D) D)) D) (E (J 729 D) D)) D) D) (E (J 2899 D) D))) (E (J 71 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : (State.power 1183 1464 17 2 2).Closed :=
  checkCertificate_sound cert_chunk27 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk28 : Certificate := (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (P (P D (E (J 43 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 67 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) D) (E (J 57 D) (E (J 59 D) D))) (E (J 61 D) (E (J 63 D) D))) D) (E (J 73 D) (E (J 77 D) D))) D) D) (E (J 117 D) (E (J 133 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 67 D) D)) D) (E (J 79 D) D)) D) D) (E (J 135 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : (State.search 15379 19040 29 3).Closed :=
  checkCertificate_sound cert_chunk28 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk29 : Certificate := (P (P (P (P (P (S (State.search 15379 19040 29 3) chunk28) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) (E (J 65 D) D))) (E (J 67 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 95 D) (E (J 99 D) D))) D) (E (J 115 D) (E (J 123 D) D))) (E (J 133 D) (E (J 145 D) D))) D) (E (J 203 D) (E (J 237 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 115 D) D)) D) (E (J 147 D) D)) (E (J 175 D) D)) D) (E (J 321 D) D)) D)) (E (J 33 D) D)))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 241 D) (E (J 263 D) D))) D) D) (E (J 557 D) (E (J 739 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 151 D) D)) (E (J 159 D) D)) D) (E (J 185 D) D)) D) D) (E (J 251 D) D)) (E (J 293 D) D)) D) D) (E (J 653 D) D)) D) D)) (E (J 49 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : (State.search 15379 19040 19 3).Closed :=
  checkCertificate_sound cert_chunk29 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk30 : Certificate := (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) (E (J 357 D) D))) D) (E (J 461 D) (E (J 513 D) D))) D) D) (E (J 1381 D) (E (J 2175 D) D))) (E (J 5635 D) D))) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 391 D) D)) D) D) (E (J 573 D) D)) D) (E (J 875 D) D)) D) D) (E (J 8599 D) D))) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : (State.power 15379 19040 17 1 2).Closed :=
  checkCertificate_sound cert_chunk30 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk31 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) (E (J 133 D) D))) (E (P (P D D) (E (J 137 D) D)) D))) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 117 D) D)) (E (J 133 D) D)) D) (E (J 205 D) D)) D) D)) (E (J 33 (P (P (P D D) (E (J 325 D) D)) D)) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 567 D) D)) D)) (E (J 49 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : (State.search 199927 247528 19 3).Closed :=
  checkCertificate_sound cert_chunk31 _ (by decide +kernel)

end OddValuation17
