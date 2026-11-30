import OddValuation17.Certificate057

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk464 : Certificate := (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) D)) D) D) D)) D) (E (P (S (State.search 26875 34364 47 3) chunk463) D) (E (P (P D (E (P D D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk464 : (State.search 625 781 43 4).Closed :=
  checkCertificate_sound cert_chunk464 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk465 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk465 : (State.search 25625 32802 53 3).Closed :=
  checkCertificate_sound cert_chunk465 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk466 : Certificate := (P (P (P (P (P (S (State.search 25625 32802 53 3) chunk465) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 175 D) D)) D) (E (J 203 D) D)) D) D) (E (J 289 D) D)) (E (J 345 D) D)) D) D) (E (J 985 D) D)) D)) (E (J 51 D) D))) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 173 D) D)) D) (E (J 193 D) D)) D) D) (E (J 239 D) D)) (E (J 263 D) D)) D) (E (J 337 D) D)) D) D) (E (J 661 D) D)) (E (J 1037 D) D)) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk466 : (State.search 25625 32802 43 3).Closed :=
  checkCertificate_sound cert_chunk466 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk467 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) (E (J 105 (P D (E D D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 195 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk467 : (State.search 23125 29678 59 3).Closed :=
  checkCertificate_sound cert_chunk467 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk468 : Certificate := (P (P (P (P (P (P (S (State.search 23125 29678 59 3) chunk467) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) (E (J 309 D) D)) (E (J 371 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 283 D) D)) (E (J 317 D) D)) D) (E (J 431 D) D)) D) D) (E (J 1141 D) D)) (E (J 3031 D) D))) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk468 : (State.search 23125 29678 47 3).Closed :=
  checkCertificate_sound cert_chunk468 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk469 : Certificate := (P (P (P (S (State.search 23125 29678 47 3) chunk468) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 309 D) D)) D) (E (J 381 D) D)) D) D) (E (J 627 D) D)) (E (J 823 D) D)) D) (E (J 2591 D) D))) (E (J 67 D) D))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) (E (J 147 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 343 D) D)) D) D) (E (J 471 D) D)) D) (E (J 661 D) D)) D) D) (E (J 2053 D) D)) (E (J 9385 D) D))) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk469 : (State.search 23125 29678 41 3).Closed :=
  checkCertificate_sound cert_chunk469 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk470 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 143 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) (E (J 181 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk470 : (State.search 19375 24992 67 3).Closed :=
  checkCertificate_sound cert_chunk470 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk471 : Certificate := (P (P (P (P (S (State.search 19375 24992 67 3) chunk470) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 (P D D)) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 175 D) D)) D) D) (E (J 205 D) D)) D) (E (J 233 D) D)) D) D) (E (J 307 D) D)) (E (J 349 D) D)) D) (E (J 491 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) (E (J 231 D) D)) D) (E (J 269 D) D)) D) D) (E (J 371 D) D)) (E (J 431 D) D)) D) (E (J 671 D) D)) D) D) (E (J 23673 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk471 : (State.search 19375 24992 59 3).Closed :=
  checkCertificate_sound cert_chunk471 _ (by decide +kernel)

end OddValuation17
