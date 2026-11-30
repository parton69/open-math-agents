import OddValuation17.Certificate009

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk80 : Certificate := (P (P (S (State.search 8281 10431 31 3) chunk79) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 111 D) (E (J 113 D) D))) D) (E (J 123 D) (E (J 125 D) D))) D) D) (E (J 149 D) (E (J 155 D) D))) (E (J 161 D) (E (J 169 D) D))) D) D) (E (J 233 D) (E (J 255 D) D))) D) D) (E (J 523 D) (E (J 681 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 1315 D) D))) (E (J 45 D) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk80 : (State.search 8281 10431 27 3).Closed :=
  checkCertificate_sound cert_chunk80 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk81 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) D)) D) (E (J 247 D) D)) D) D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1431 D) (E (J 1947 D) D))) (E (J 3145 D) (E (J 8181 D) D)))) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 313 D) D)) D) (E (J 353 D) D)) (E (J 379 D) D)) D) (E (J 447 D) D)) D) D) D) (E (J 757 D) D)) D) D) (E (J 1931 D) D)) D)) (E (J 79 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk81 : (State.power 8281 10431 23 1 2).Closed :=
  checkCertificate_sound cert_chunk81 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk82 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 365 D) D)) D) (E (J 369 D) D)) (E (J 371 D) D)) D) D) D) D) (E (J 383 D) D)) D) D) (E (J 391 D) D)) D) D) D) D) D) D) (E (J 413 D) D)) D) (E (J 419 D) D)) (E (J 423 D) D)) D) (E (J 431 D) D)) D) D) D) D) D) D) (E (J 461 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 495 D) D)) D) (E (J 507 D) D)) D) D) (E (J 529 D) D)) (E (J 537 D) D)) D) D) (E (J 563 D) D)) D) D) (E (J 593 D) D)) D) D) (E (J 627 D) D)) D) D) D) D) (E (J 699 D) D)) (E (J 717 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk82 : (State.search 157339 208620 239 2).Closed :=
  checkCertificate_sound cert_chunk82 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk83 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 115 D) D)) D) (E (J 147 D) D)) (E (J 175 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) (E (J 585 D) D)) (E (J 1675 D) D))) (E (J 41 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk83 : (State.search 107653 135660 31 3).Closed :=
  checkCertificate_sound cert_chunk83 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk84 : Certificate := (P (P (P (P (S (State.search 107653 135660 31 3) chunk83) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 173 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 671 D) D)) D)) (E (J 45 D) D))) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) (E (J 151 D) D)) D) D) (E (J 159 D) D)) D) (E (J 165 D) D)) D) D) D) D) D) D) (E (J 197 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 275 D) D)) D) D) D) (E (J 369 D) D)) D) D) (E (J 523 D) D)) D) (E (J 765 D) D)) D) D) (E (J 3595 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk84 : (State.search 107653 135660 23 3).Closed :=
  checkCertificate_sound cert_chunk84 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk85 : Certificate := (E (J 17 (P (P (P (P (S (State.search 8281 10431 27 3) chunk80) D) (S (State.power 8281 10431 23 1 2) chunk81)) D) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 157339 208620 239 2) chunk82) D) D) (E (J 777 D) D)) D) (E (J 823 D) D)) (E (J 851 D) D)) D) (E (J 911 D) D)) D) D) D) D) D) (E (J 1187 D) D)) D) D) D) D) D) (E (J 1793 D) D)) (E (J 1971 D) D)) D) (E (J 2485 D) D)) (E (J 2869 D) D)) D) D) D) D) (E (J 16467 D) D))) (E (J 339 D) (E (J 355 D) D))))) (E (J 17 (P (P (S (State.search 107653 135660 23 3) chunk84) D) (E (J 193 D) (E (J 395 D) D)))) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 81 D) D)) D) D)) (E (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 115 D) D)) D) (E (J 147 D) D)) (E (J 177 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 277 D) D)) D) (E (J 597 D) D)) (E (J 1769 D) D))) D)) (E (J 43 (P (P (P (P (P (P D D) (E (J 261 D) D)) D) D) (E (J 687 D) D)) D)) D)) D) D) (E (J 71 D) D)) D) (E (J 193 D) (E (J 401 D) D)))) (E (J 17 (P (P (P D (E (J 71 D) D)) D) (E (J 193 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk85 : (State.power 49 57 13 2 3).Closed :=
  checkCertificate_sound cert_chunk85 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk86 : Certificate := (P (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (J 69 D) (E (J 69 D) D))) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 89 D) D))) D) D) (E (J 103 D) (E (J 107 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (P D D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) (E (J 79 D) D))) (E (J 79 D) (E (J 81 D) D))) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 97 D) (E (J 101 D) D))) (E (J 103 D) (E (J 107 D) D))) D) D) (E (J 129 D) (E (J 135 D) D))) D) D) (E (J 185 D) (E (J 201 D) (E (J 201 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) (E (J 225 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 139 D) D)) D) D) (E (J 205 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk86 : (State.search 539 684 43 3).Closed :=
  checkCertificate_sound cert_chunk86 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk87 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 87 D) (E (J 89 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) D) (E (J 233 D) (E (J 259 D) (E (J 261 D) D)))) D) (E (J 425 D) (E (J 547 D) (E (J 551 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) (E (J 175 D) D))) D) D) (E (J 269 D) (E (J 305 D) D))) D) (E (J 563 D) (E (J 803 D) D))) (E (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) D) (E (J 271 D) D)) D) (E (J 569 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk87 : (State.power 539 684 41 1 2).Closed :=
  checkCertificate_sound cert_chunk87 _ (by decide +kernel)

end OddValuation17
