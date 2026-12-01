import OddValuation17.Certificate108

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk872 : Certificate := (P (P (P (P (S (State.search 23177 30096 61 3) chunk871) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 257 D) D)) D) D) (E (J 271 D) D)) D) (E (J 283 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 329 D) D)) (E (J 339 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 421 D) D)) D) D) (E (J 491 D) D)) D) (E (J 555 D) D)) D) D) D) D) D) D) (E (J 1201 D) D)) D) (E (J 1957 D) D)) (E (J 2935 D) D)) D)) D)) D) D) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 445 D) D)) (E (J 457 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 559 D) D)) D) (E (J 609 D) D)) D) D) (E (J 709 D) D)) D) D) (E (J 863 D) D)) (E (J 935 D) D)) D) D) D) D) (E (J 1695 D) D)) (E (J 2059 D) D)) D) D) (E (J 6515 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk872 : (State.search 23177 30096 53 3).Closed :=
  checkCertificate_sound cert_chunk872 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk873 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) (E (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 191 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk873 : (State.search 22099 28728 97 3).Closed :=
  checkCertificate_sound cert_chunk873 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk874 : Certificate := (P (P (P (P (P (P (P (S (State.search 22099 28728 97 3) chunk873) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 285 D) D)) D) (E (J 321 D) D)) D) D) D) (E (J 455 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk874 : (State.search 22099 28728 83 3).Closed :=
  checkCertificate_sound cert_chunk874 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk875 : Certificate := (P (P (P (P (P (S (State.search 22099 28728 83 3) chunk874) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 165 D) D)) D) D) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) (E (J 193 D) D)) D) (E (J 203 D) D)) D) D) D) D) D) D) (E (J 253 D) D)) D) (E (J 275 D) D)) (E (J 289 D) D)) D) (E (J 321 D) D)) (E (J 343 D) D)) D) (E (J 399 D) D)) D) D) D) (E (J 629 D) D)) D) D) (E (J 1269 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 411 D) D)) D) (E (J 481 D) D)) (E (J 531 D) D)) D) (E (J 675 D) D)) D) D) D) (E (J 1775 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk875 : (State.search 22099 28728 73 3).Closed :=
  checkCertificate_sound cert_chunk875 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk876 : Certificate := (P (P (P (S (State.search 22099 28728 73 3) chunk875) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 191 D) D)) D) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 239 D) D)) (E (J 245 D) D)) D) D) (E (J 267 D) D)) D) (E (J 285 D) D)) D) D) D) D) D) D) (E (J 393 D) D)) D) (E (J 449 D) D)) (E (J 487 D) D)) D) (E (J 589 D) D)) (E (J 665 D) D)) D) (E (J 909 D) D)) D) D) D) (E (J 5475 D) D))) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 307 D) D)) D) D) (E (J 341 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) D) (E (J 583 D) D)) D) (E (J 717 D) D)) (E (J 817 D) D)) D) (E (J 1155 D) D)) (E (J 1481 D) D)) D) (E (J 3695 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk876 : (State.search 22099 28728 67 3).Closed :=
  checkCertificate_sound cert_chunk876 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk877 : Certificate := (P (P (P (P (S (State.search 22099 28728 67 3) chunk876) D) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) D) (E (J 321 D) D)) D) (E (J 337 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 403 D) D)) (E (J 417 D) D)) D) D) D) D) (E (J 523 D) D)) (E (J 553 D) D)) D) D) (E (J 677 D) D)) D) (E (J 807 D) D)) D) D) D) D) D) D) (E (J 3689 D) D)) D)) D)) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 337 D) D)) D) D) (E (J 361 D) D)) D) D) (E (J 389 D) D)) D) (E (J 413 D) D)) D) D) (E (J 457 D) D)) D) D) (E (J 517 D) D)) (E (J 541 D) D)) D) D) D) D) (E (J 731 D) D)) (E (J 791 D) D)) D) D) (E (J 1075 D) D)) D) (E (J 1445 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk877 : (State.search 22099 28728 59 3).Closed :=
  checkCertificate_sound cert_chunk877 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk878 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 539 684 67 4) chunk857) D) D) (E (P (P (S (State.search 32879 42408 67 3) chunk858) D) D) D)) (E (S (State.search 31801 41040 61 3) chunk860) D)) D) D) (E (P (P (S (State.search 28567 36936 59 3) chunk863) D) D) D)) D) D) (E (P (P (S (State.search 25333 32832 53 3) chunk867) D) D) D)) D) (E (P (P (P (P (S (State.search 23177 30096 53 3) chunk872) D) D) (E (J 183 (P (P (P D D) D) D)) (E (J 201 D) D))) D) (E (P (P (P D D) (E (J 203 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (S (State.search 22099 28728 59 3) chunk877) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 877 D) D)) (E (J 927 D) D)) D) D) (E (J 1127 D) D)) D) D) (E (J 1471 D) D)) D) (E (J 1873 D) D)) D) D) (E (J 3323 D) D)) D) D) (E (J 20257 D) D))) D)) D) D) (E (J 231 D) (E (J 259 D) D))) D) (E (J 423 D) (E (J 547 D) D))) (E (P (P (P (P (P D D) D) (E (J 269 D) D)) D) (E (J 563 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk878 : (State.search 539 684 41 4).Closed :=
  checkCertificate_sound cert_chunk878 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk879 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 137 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) (E (J 165 D) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 207 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) (E (J 177 D) D)) D) D) D) D) D) D) (E (J 215 D) D)) D) (E (J 231 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk879 : (State.search 19943 25992 107 3).Closed :=
  checkCertificate_sound cert_chunk879 _ (by decide +kernel)

end OddValuation17
