import OddValuation17.Certificate071

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk576 : Certificate := (P (P (P (P (S (State.search 62951 79632 37 3) chunk575) D) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 245 D) D)) D) D) (E (J 457 D) D)) D) D)) (E (J 49 D) D))) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 255 D) D)) D) D) (E (J 405 D) D)) (E (J 521 D) D)) D) D) (E (J 34459 D) D))) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk576 : (State.search 62951 79632 29 3).Closed :=
  checkCertificate_sound cert_chunk576 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk577 : Certificate := (E (P (P (P (P (P (P (P (P (S (State.search 2737 3456 41 3) chunk572) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) (E (J 73 D) D))) D) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 87 D) (E (J 89 D) D))) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) (E (J 209 D) (E (J 235 D) D))) (E (J 273 D) (E (J 323 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) (E (J 245 D) D)) (E (J 337 D) D)) D) D))) D) D) (S (State.power 2737 3456 31 1 2) chunk573)) (S (State.power 2737 3456 29 1 2) chunk574)) D) D) (E (P (P (S (State.search 62951 79632 29 3) chunk576) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 117 D) D)) D) D)) (E (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 183 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) D) (E (J 345 D) D)) (E (J 561 D) D)) D) D)) D) D) (E (J 47 (P (P (P D (E (J 475 D) D)) D) D)) D)) (E (J 53 (P D D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk577 : (State.power 119 144 23 1 3).Closed :=
  checkCertificate_sound cert_chunk577 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk578 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (J 69 D) D))) D) D) (E (P (P (P D (E (J 69 D) D)) D) D) D))) (E (P (P (P (P D (E (J 71 D) (E (J 71 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) (E (J 77 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 93 D) (E (J 95 D) D))) (E (J 97 D) (E (J 101 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 91 D) D))) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 127 D) (E (J 131 D) D))) D) D) (E (J 167 D) (E (J 177 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 181 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk578 : (State.search 2261 2880 47 3).Closed :=
  checkCertificate_sound cert_chunk578 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk579 : Certificate := (P (P (S (State.search 2261 2880 47 3) chunk578) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 93 D) D))) D) (E (J 99 D) (E (J 99 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 115 D) (E (J 117 D) D))) D) (E (J 127 D) (E (J 129 D) D))) D) D) (E (J 155 D) (E (J 161 D) D))) (E (J 169 D) (E (J 177 D) D))) D) D) (E (J 249 D) (E (J 273 D) D))) D) D) (E (J 603 D) (E (J 823 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 169 D) D)) (E (J 185 D) D)) D) D) (E (J 287 D) D)) D) D) (E (J 887 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk579 : (State.search 2261 2880 43 3).Closed :=
  checkCertificate_sound cert_chunk579 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk580 : Certificate := (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 125 D) (E (J 127 D) D))) (E (J 131 D) (E (J 135 D) D))) D) (E (J 147 D) (E (J 151 D) D))) D) D) (E (J 187 D) (E (J 197 D) D))) (E (J 209 D) (E (J 221 D) D))) D) D) (E (J 343 D) (E (J 391 D) D))) D) D) (E (J 1825 D) (E (J 9537 D) D)))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) (E (J 135 D) D)) (E (J 141 D) D)) D) (E (J 161 D) D)) D) D) (E (J 209 D) D)) (E (J 237 D) D)) D) D) (E (J 429 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk580 : (State.power 2261 2880 41 1 2).Closed :=
  checkCertificate_sound cert_chunk580 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk581 : Certificate := (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) (E (J 115 D) D))) D) D) D) (E (J 127 D) (E (J 129 D) D))) D) D) (E (J 141 D) (E (J 145 D) D))) D) (E (J 155 D) (E (J 159 D) D))) D) D) (E (J 183 D) (E (J 191 D) D))) (E (J 197 D) (E (J 205 D) D))) D) (E (J 237 D) (E (J 249 D) D))) D) D) (E (J 361 D) (E (J 399 D) D))) (E (J 449 D) (E (J 515 D) D))) D) D) (E (J 2953 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 231 D) D)) D) (E (J 285 D) D)) D) D) (E (J 485 D) D)) (E (J 661 D) D)) D) D)) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk581 : (State.power 2261 2880 37 1 2).Closed :=
  checkCertificate_sound cert_chunk581 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk582 : Certificate := (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 243 D) (E (J 249 D) D))) D) (E (J 271 D) (E (J 279 D) D))) D) D) D) (E (J 359 D) (E (J 377 D) D))) D) D) (E (J 507 D) (E (J 545 D) D))) D) (E (J 729 D) (E (J 823 D) D))) D) D) (E (J 2901 D) (E (J 6267 D) D)))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) (E (J 159 D) D)) D) D) D) D) (E (J 173 D) D)) (E (J 175 D) D)) D) D) (E (J 187 D) D)) D) (E (J 195 D) D)) D) D) D) D) D) D) (E (J 241 D) D)) D) (E (J 261 D) D)) (E (J 275 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 371 D) D)) D) D) D) (E (J 565 D) D)) D) D) (E (J 1035 D) D)) D) (E (J 2747 D) D)) D)) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk582 : (State.power 2261 2880 31 1 2).Closed :=
  checkCertificate_sound cert_chunk582 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk583 : Certificate := (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 221 D) D)) D) D) (E (J 237 (P D (E D D))) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 375 D) D)) (E (J 401 D) D)) D) (E (J 467 D) (E (J 489 D) D))) (E (J 513 D) (E (J 541 D) D))) D) (E (J 649 D) (E (J 697 D) D))) D) D) D) (E (J 1601 D) (E (J 2003 D) D))) D) D)) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) D) (E (J 247 D) D)) (E (J 253 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 295 D) D)) D) D) (E (J 329 D) D)) D) (E (J 355 D) D)) D) D) D) D) D) D) (E (J 543 D) D)) D) (E (J 659 D) D)) (E (J 743 D) D)) D) (E (J 1013 D) D)) (E (J 1255 D) D)) D) (E (J 2549 D) D)) D)) (E (J 93 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk583 : (State.power 2261 2880 29 1 2).Closed :=
  checkCertificate_sound cert_chunk583 _ (by decide +kernel)

end OddValuation17
